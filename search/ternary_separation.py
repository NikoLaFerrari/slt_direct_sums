#!/usr/bin/env python3
"""Rational and integer tests for Three labels suffice to hide the uniform
convergence rate of a product. These check ingredients of the written proof.
They do not give values of the asymptotic thresholds in m and d.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Enable assertions to run these checks")


def compositions(n, d):
    if d == 1:
        yield (n,)
    else:
        for x in range(n + 1):
            for tail in compositions(n-x, d-1):
                yield (x,) + tail


def row_tests():
    cases = 0
    for m, d, length in [(2, 1, 13), (3, 2, 28), (4, 2, 40), (4, 3, 144)]:
        words = list(product(range(m), repeat=d))
        na = len(words)
        assert length+1 > 2*(na+3)
        ordinary = [(j, i) for j in range(d) for i in range(m)]
        comparison = [('x', k) for k in range(1, length+1)]
        exceptional = [('z', k) for k in range(length+1)]

        def row(u, y, second):
            j, i = u
            main = tuple(int(i == a[j]) == y if isinstance(j, int) else y == 2 for a in words)
            if j == 'x':
                extra = tuple(y == (0 if i < l else 1 if i == l else 2) for l in range(1, length+1))
            elif j == 'z':
                extra = tuple(y == int(second and i == l) for l in range(1, length+1))
            else:
                extra = (y == 2,)*length
            return main + extra

        old, new = [{row(u, y, second) for u in ordinary+comparison+exceptional
                     for y in range(3)} for second in (False, True)]
        assert old <= new
        assert new - old <= {(False,)*na + tuple(i != l for i in range(length))
                             for l in range(length)}
        assert (True,)*na + (False,)*length in old
        for l in range(length):
            assert (False,)*na + tuple(i == l for i in range(length)) in old
        for u in ordinary:
            for y in (0, 1):
                assert not any(row(u, y, True)[na:])
        assert 1-F(2*(na+2), length+1) > F(2, length+1)
        cases += len(new)
    print("Finite observation matrices, rows across instances", cases)


def nested_tests():
    cases = 0
    for a, b, na, nb in product(range(9), range(9), range(4), range(4)):
        if a + b > 8:
            continue
        base = a*(na > 0) + b*(nb > 0)
        lower_pos = base + b*(na > 0 and not nb)
        lower_neg = base + a*(nb > 0 and not na)
        for x, y in ((0, 0), (0, 1), (1, 1)):
            positive_cost = a*x + b*y + 8*(na*(1-x) + nb*(1-y))
            negative_cost = a*(1-x) + b*(1-y) + 8*(na*x + nb*y)
            assert positive_cost >= lower_pos and negative_cost >= lower_neg
            cases += 1
        assert 4*(a*a + b*b + a*b) >= 3*(a+b)**2
    print("Nested-label cost tests", cases)


def insert(k, j):
    return k[:j]+(k[j]+1,)+k[j+1:]


def mass(k, w):
    return prod(a**i for i, a in zip(k, w))


def score(k, w, n):
    """Integer value (total weight times count deviation) by enumerating the
    m hypotheses at a slot with two further external outcomes, bits 0/1."""
    m = (len(k)-2)//2
    Q = sum(w)
    z = [v*Q-n*u for v, u in zip(k, w)]
    by_concept = [z[i] + sum(z[m:2*m])-z[m+i]+z[-1] for i in range(m)]
    v = [z[i]-z[m+i] for i in range(m)]
    signed_total = sum(z[:2*m])-sum(v)+max(v)+min(v)
    B = max(by_concept)+min(by_concept)
    assert B == signed_total+2*z[-1]
    return max(map(abs, by_concept)), B, v


def derivative(w, n, b):
    """Three separate calculations: exact polynomial differentiation, a
    leave-one-out expression, and its lower bound using the selected sign."""
    m = (len(w)-2)//2
    target = 2*m+b
    assert w[target] > 0
    direction = [int(i < m)-m*int(i == target) for i in range(len(w))]
    Q = sum(w)

    def winner(B):
        return 1 if B > 0 or (B == 0 and b) else -1

    def ways(k):
        return factorial(sum(k))//prod(map(factorial, k))

    direct = center = 0
    for k in compositions(n, len(w)):
        p = ways(k)
        slope = sum(direction[i]*a*mass(k[:i]+(a-1,)+k[i+1:], w)
                    for i, a in enumerate(k) if a and direction[i])
        val, B, _ = score(k, w, n)
        signed = p*mass(k, w)*winner(B)*(m*b-1)
        center += signed
        direct += p*slope*val+n*signed
    shift = gain = adverse = 0
    for k in compositions(n-1, len(w)):
        p = ways(k)*mass(k, w)
        if not p:
            continue
        _, B, v = score(k, w, n)
        sigma = winner(B)
        initial = max(sigma*h for h in v)
        g = sum(max(sigma*(h+Q*(i == j)) for j, h in enumerate(v)) - initial
                for i in range(m)) - sigma*Q
        sorted_v = sorted(sigma*h for h in v)
        assert g >= max(0, Q-sorted_v[-1]+sorted_v[-2])
        gain += p*g
        adverse += 4*m*Q*p*(abs(B) <= 2*Q)
        old = score(insert(k, target), w, n)[0]
        shift += p*sum(score(insert(k, j), w, n)[0]-old for j in range(m))
    assert direct == n*(shift+center)
    assert direct >= n*(gain-adverse)
    return F(direct, n*m*Q**n)


def derivatives():
    trials = 0
    for m in (3, 4):
        for signs in [(1, 0), (0, 1), (1, 1), (4, 1)]:
            for use in (1, m):
                w = tuple(s*(i < use) for s in signs for i in range(m)) + (2, 3)
                for n in range(2, 6):
                    for b in (0, 1):
                        derivative(w, n, b)
                        trials += 1
    print("Signed derivative identities, both transferred bits", trials)


def conditional_splits():
    """Enumerate multinomial counts with the proposed extreme alternatives
    0,1. Pair the outcome at 0 with 2, and outcomes 3 and 4 with each other.
    In this check there is one active outcome per alternative and 3,4 have
    the same sign. The law of the pair splits must factor exactly."""
    states = pairs = 0
    for weights in [(0, 0, 3, 4, 5), (1, 0, 5, 6, 8), (2, 1, 5, 4, 7)]:
        Q = sum(weights)
        n = 12
        conditional = defaultdict(dict)
        for k in compositions(n, 5):
            prob = mass(k, weights)*factorial(n)//prod(map(factorial, k))
            if prob == 0:
                continue
            conditional[k[1], k[0]+k[2]][k[0], k[3]] = prob
        assert sum(sum(row.values()) for row in conditional.values()) == Q**n

        for (u, t), cells in conditional.items():
            r = n-u-t
            total = sum(cells.values())
            p = F(weights[0], weights[0]+weights[2])
            h = F(weights[3], weights[3]+weights[4])
            mean = t*p
            for (j, v), mass_jv in cells.items():
                assert F(mass_jv, total) == (
                    comb(t, j)*p**j*(1-p)**(t-j)*comb(r, v)*h**v*(1-h)**(r-v))
            pairs += 1
            for signs in product((-1, 1), repeat=4):
                eps = signs + (signs[-1],)
                events = defaultdict(set)
                real_hits = defaultdict(set)
                for j, v in cells:
                    counts = (j, u, t-j, v, r-v)
                    z = [s*(q*Q-n*w) for s, q, w in zip(eps, counts, weights)]
                    candidate = -sum(z[2:])
                    events[j].add(candidate)
                    size = abs(z[0])+abs(z[1])
                    before = abs(mean*Q-n*weights[0])+abs(z[1])
                    assert size <= before + abs(j-mean)*Q
                    if min(z) == z[0] and max(z) == z[1]:
                        real_hits[j].add(v)
                        assert candidate == -sum(z)+min(z)+max(z)
                        assert abs(z[3]) <= size
                        assert len(real_hits[j]) <= 1+2*size//Q
                    states += 1
                assert all(len(s) == 1 for s in events.values())
                values = sorted(next(iter(s)) for s in events.values())
                assert all(y-x == Q for x, y in zip(values, values[1:]))
                assert all(values[i+5]-values[i] > 4*Q for i in range(len(values)-5))
    print("Exact conditional pair laws", pairs, "signed configurations", states)


if __name__ == "__main__":
    row_tests()
    nested_tests()
    derivatives()
    conditional_splits()
    print("All checks passed.")

