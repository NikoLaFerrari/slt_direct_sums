#!/usr/bin/env python3
"""Exact finite checks for Oscillation at a fixed input law.

Run python3 -B search/fixed_oscillation.py from the project root.
The palette, orientation and risk checks use integers and Fractions.
The final estimate uses rigorous rational intervals for exponentials.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def cycle(v):
    return [(v[i-1], x) for i, x in enumerate(v)]


def move_miss(v, start, end):
    # Initially miss the head of each edge in its cyclic orientation.
    a = {e: e[1] for e in cycle(v)}
    i = v.index(start)
    while v[i] != end:
        a[(v[i-1], v[i])] = v[i-1]
        i = (i-1) % len(v)
    return a


def anchor(k):
    N = 4*k+1
    L = list(range(2*k+1))
    R = list(range(2*k+1, N))
    v, w = L[0], R[0]
    bridge = (v, w)
    color = {e: i % 2 for i, e in enumerate(cycle(R))}
    edges = cycle(L)
    odd = edges[2]
    color[odd] = color[bridge] = 2
    for i, edge in enumerate(edges[3:]+edges[:2]):
        color[edge] = i % 2
    assert len(color) == N+1
    for x in range(N):
        incident = [c for e, c in color.items() if x in e]
        assert len(incident) == len(set(incident))
    all_miss = Counter()
    residual = Counter()
    for x in range(N):
        miss = move_miss(L, v, x if x in L else v)
        miss.update(move_miss(R, w, x if x in R else w))
        miss[bridge] = v if x in L else w
        assert miss.keys() == color.keys()
        assert all(miss[e] in e for e in miss)
        assert Counter(miss.values()) == Counter([*range(N), x])
        all_miss.update(miss.values())
        if x != v:
            # One cycle at a time, never missing v.
            residual.update(t for e, t in miss.items()
                            if (x in R and (e == bridge or e[0] in R))
                            or (x in L and e[0] in L and e != bridge))
    assert all_miss == Counter({i: N+1 for i in range(N)})
    assert residual == Counter({i: 2*k+1 for i in range(1, N)})
    return N


def law(d, p, x, alpha):
    # Represent a test type by its unique nontrivial equality class.
    # All leftover points distinguish every target.
    blocks = {}
    c, s = p*(1-x), p*(1-alpha*x)
    for i in range(3):
        others = [3+i*(d-2)+z for z in range(d-2)]
        group = frozenset([i, (i+1) % 3, *others])
        blocks[group] = c
        for pair in combinations(sorted(group), 2):
            assert frozenset(pair) not in blocks
            blocks[frozenset(pair)] = s-c
    blocks[frozenset()] = 1-sum(blocks.values())
    assert all(weight > 0 for weight in blocks.values())
    return blocks


def conditional_success(V, f, A, z):
    # Given the training version set V and a test point of type A.
    if len(V) == 1 or V <= A:
        return Q(1)
    if len(V) == 2:
        if sum(x < 3 for x in V) == 1:
            return 1-z if f < 3 else z
        return Q(1, 2)
    if len(A) == 2 and A < V:
        return Q(int(f in A))
    centers = [x for x in V if x < 3]
    assert len(centers) == 2
    return Q(sum(x == f or (x in A and f in A) for x in centers), 2)


def check_component(d, p, x, alpha, upto):
    B = Q(d, 2)
    c, s = p*(1-x), p*(1-alpha*x)
    types = law(d, p, x, alpha)
    H = frozenset(range(3*(d-1)))
    checks = balance = 0
    states = {H: Q(1)}
    # Track one common input law for each list of indistinguishable histories.
    for n in range(1, upto+1):
        next_counts = Counter()
        for V, prob in states.items():
            for A, mass in types.items():
                together = V & A
                if together:
                    next_counts[together] += prob*mass
                for f in V - A:
                    next_counts[frozenset({f})] += prob*mass
        states = next_counts
        W = B*(1-s)*s**n-(B-1)*(1-c)*c**n
        z = Q(1, 4)-Q(d-2, 4)*(s-c)*c**n/((1-s)*(s**n-c**n))
        assert 0 < z < Q(1, 4)
        loss = Counter()
        uniform_prior = Q(0)
        for V, prob in states.items():
            if len(V) == 1:
                continue
            assert prob == (s**n - c**n if len(V) == 2 else c**n)
            for A, mass in types.items():
                good = {f: conditional_success(V, f, A, z) for f in V}
                best = max(len(V & A), 1)
                assert sum(good.values()) == best
                uniform_prior += prob*mass*(len(V)-best)
                for f, u in good.items():
                    loss[f] += prob*mass*(1-u)
                checks += 1
        assert uniform_prior == len(H)*W
        for f in H:
            assert sum(v for V, v in states.items() if f in V) == 1
            assert loss[f] == W
            balance += 1
    return checks, balance


def negexp(t):
    # Bound exp(-t) by alternating partial sums at t/64 and repeat squaring.
    assert 0 <= t <= 64
    term = total = Q(1)
    for i in range(1, 17):
        term *= -t / (64*i)
        total += term
    return (total-term)**64, total**64


def profiles():
    tests = 0
    p = Q(1, 1024)
    for d, j, n, alpha in product((3, 4), (2, 4, 8, 10), (1, 3, 16, 120, 256),
                                   [Q(1, 16), Q(1, 8), Q(1, 4)]):
        x = Q(1, 2**j)
        eta = p/(1-p)
        B = Q(d, 2)
        value = B*(1+eta*alpha*x)*(1-alpha*x)**n-(B-1)*(1+eta*x)*(1-x)**n
        lo, hi = negexp(n*x)
        slo, shi = negexp(n*x*alpha)
        assert value-5*x <= B*slo-(B-1)*hi <= B*shi-(B-1)*lo <= value+5*x
        tests += 1
    # In the explicit example M=(15/8)*2^(-1/5).
    assert Q(15, 8)**5 / 2 < (Q(5, 3)-Q(5, 256))**5
    assert Q(979, 1000)**5 < Q(9, 8)**5/2 < Q(98, 100)**5
    return tests


if __name__ == "__main__":
    sizes = [anchor(k) for k in range(2, 43)]
    print("Proper edge colorings", len(sizes), "single-extra-miss assignments", sum(sizes))
    checks = balance = 0
    for d, p, x, alpha in product((3, 4), [Q(1, 1024), Q(1, 2048)],
                                   [Q(1, 8), Q(1, 256)], [Q(1, 16), Q(1, 7), Q(1, 4)]):
        a, b = check_component(d, p, x, alpha, 10)
        checks += a
        balance += b
    print("Conditional optimality checks", checks, "individual target losses", balance)
    print("Rational enclosures of the profile approximation", profiles())
    print("All checks passed.")

