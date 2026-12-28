#!/usr/bin/env python3
"""Rational and integer tests for Three labels suffice to hide the uniform
convergence rate of a product. These check ingredients of the written proof.
Four alternatives per slot suffice. The threshold in d remains existential.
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
    """The actual finite nested tables. One integer encodes a whole row."""
    seen = 0
    for m, d, s, length in [(4, 8, 1, 26), (4, 8, 4, 32), (4, 8, 9, 44),
                            (5, 8, 5, 34)]:
        assert length % 2 == 0 and length >= 2*s+24
        na = m**d
        A = (1 << na)-1
        Q = (1 << length)-1
        H = (1 << s)-1
        # First m^d bits are the words, followed by Q and H.
        # Most significant base-m digit is at slot d-1.
        core = []
        masks = []
        for j in range(d):
            step = m**j
            unit = (A // ((1 << (step*m))-1))*((1 << step)-1)
            key = [unit << (step*i) for i in range(m)]
            assert sum(key) == A
            core.extend((A ^ x, x, 0) for x in key)
            masks.extend(key[:-1])
        exterior = []
        for i in range(length):
            low = (1 << i)-1
            q = (Q ^ (low | 1 << i), 1 << i, low)
            h = (0, H, 0) if i % 2 == 0 else (H, 0, 0)
            exterior.append((q, h))
        for i in range(s+1):
            at = (1 << (i-1)) if i else 0
            exterior.append(((Q, 0, 0), (H ^ at, at, 0)))
        assert len(exterior) == length+s+1
        extra = [(Q, H)]  # Label two on an ordinary input.
        witnesses = masks.copy()
        for i, (q, h) in enumerate(exterior):
            assert sum(q) == Q and sum(h) == H
            extra.extend(zip(q, h))
            if i < length:
                witnesses.append((q[1] | (h[1] << length)) << na)
            else:
                assert q == (Q, 0, 0)
        # Reconstruct the Q/H dichotomy, including the z and label-two rows.
        for family in range(2):
            all_bits = (Q, H)[family]
            sets = set(row[family] for row in extra)
            for x, y in product(sets, repeat=2):
                assert not all((x & y, x & ~y, ~x & y, all_bits & ~(x | y)))
        # Every row of label one on the comparison inputs is a Q singleton.
        X = [q[1] for q, _ in exterior[:length]]
        assert X == [1 << i for i in range(length)]
        for bit in range(s):
            assert sum((h[1] >> bit) & 1 for _, h in exterior[:length]) == length//2
        for i, (q, h) in enumerate(exterior):
            for y in range(3):
                if i < length and y == 1:
                    continue
                assert q[y] & (q[y]+1) == 0 or (Q ^ q[y]) & ((Q ^ q[y])+1) == 0
        # Uniform support with one isolating column per row, tested directly.
        D = d*(m-1)
        assert len(witnesses) == D+length
        for i, row in enumerate(witnesses):
            if i < D:
                j, v = divmod(i, m-1)
                col = na-1-(m-1-v)*(m**j)
            else:
                col = na+i-D
            assert col < na+length
            assert all(((x >> col) & 1) == (r == i) for r, x in enumerate(witnesses))
        assert all(not x >> na for x in masks)
        assert all(not (x & A) for x in witnesses[D:])
        assert all(not (x|y) >> na and x+y == A and u == 0 for x, y, u in core)
        seen += 3*(len(core)+len(exterior))
    print("Nested tables, all labeled rows", seen)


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


def nested_signs():
    """Optimize the rule and sign separately for each ordered sample.

    Scores are multiplied by W, the denominator of the law. Each slot
    accepts neither type, just the right type, or both. An extra outcome
    has a free bit, equivalent to a slot with zero left mass. The table
    collects both signed optima, preserving their dependence under ties.
    """
    def values(slots, extra, n):
        W = sum(a+b for a, b in slots)+sum(extra)
        d = len(slots)
        largest = max(a+b for a, b in slots)
        assert n*largest <= W
        R = F(d*largest, W)
        keep = 1-F(sum(extra), W)
        lam = F(n, d)
        flows = {(0, 0, 0): 1}
        for a, b in slots + [(0, x) for x in extra]:
            step = defaultdict(int)
            for i in range(n+1 if a else 1):
                for j in range(n-i+1 if b else 1):
                    x, y = W*i-n*a, W*j-n*b
                    pos, neg = max(0, y, x+y), max(0, -y, -x-y)
                    share = comb(i+j, i)*a**i*b**j
                    for (k, u, v), weight in flows.items():
                        if k+i+j <= n:
                            step[k+i+j, u+pos, v+neg] += weight*share*comb(k+i+j, k)
            flows = step
        table = {(u, v): w for (k, u, v), w in flows.items() if k == n}
        assert sum(table.values()) == W**n
        # Maximize signed score after subtracting the mismatch penalty.
        # This checks both fixed signs against *every* sample-dependent sign.
        def cost(fine, other):
            total = sum(w*max(u-fine, v-other) for (u, v), w in table.items())
            return (n-F(total, W**(n+1)))/(n*lam)
        fee = n*n*largest
        worst = cost(0, 0)
        fixed = min(cost(fee, 0), cost(0, fee))
        margin = F(2, 3) + F(19, 960) - F(1, 3*n) - F(4, 3)*(1-keep) - lam*R**2
        margin_fixed = F(3, 2)*keep-F(3, 4)-lam*R**2
        assert worst >= margin and fixed >= margin_fixed
        return (int(margin > 0), int(margin_fixed > 0), int(fixed > worst))

    checks = []
    for d in (8, 24, 48):
        for a, b in ((1, 1), (2, 1), (3, 1), (0, 3)):
            for extra in ([], [1, 1], [1, 2, 4]):
                for n in (2, 3, 5):
                    # Symmetric, biased and locally inhomogeneous laws
                    for third in ((a, b), (b, a), (a+1, b)):
                        cases = [(a, b)]*(3*d//4) + [third]*(d//4)
                        checks.append(values(cases, extra, n))
    both, fixed, strict = (sum(x) for x in zip(*checks))
    assert both and fixed and strict
    assert F(4, 3)-F(3, 5)-F(3, 64)-F(2, 3) == F(19, 960)
    print("Both signed maxima on ordered samples", len(checks),
          "positive bounds", both, fixed, "strict gain from sign choice", strict)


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


def count_mean(w, n):
    total = sum(w)
    z = 0
    for k in compositions(n, len(w)):
        ways = factorial(n)//prod(map(factorial, k))
        prob = ways*mass(k, w)
        if prob:
            z += prob*score(k, w, n)[0]
    return F(z, total**(n+1))


def exterior_tests():
    """Enumerate the two external bits and counts on d ordinary atoms.
    Both the full power set of external columns and the full set of
    ordinary patterns are present. Calculate all suprema directly."""
    cases = 0
    for d, n in product((2, 4), range(2, 6)):
        for i, j in product(range(5), repeat=2):
            w = (2,)*d + (i, j)
            Q = sum(w)
            t = F(n*(i+j), Q)
            if t > F(n, 2):
                continue
            loss = loss_core = 0
            for k in compositions(n, d+2):
                prob = mass(k, w)*(factorial(n)//prod(map(factorial, k)))
                if not prob:
                    continue
                z = [a*Q-n*b for a, b in zip(k, w)]
                X = max(sum(max(0, v*g) for v in z[:-2])+g*z[-1] for g in (-1, 1))
                Y = max(sum(max(0, v*g) for v in z[-2:]) for g in (-1, 1))
                loss += prob*(n*Q-max(X, Y))
                loss_core += prob*(n*Q-X)
                cases += 1
            assert F(loss, Q**(n+1)) >= t**2/(64*(1+t))
            if not i or not j:
                # The matched sparse law uses just one external bit.
                assert F(loss_core, Q**(n+1)) <= F(n*n, d)+t*t
    print("External mass and sparse witnesses, sample count vectors", cases)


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
    shift = gain = adverse = bonus = window = 0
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
        old, after, _ = score(insert(k, target), w, n)
        assert after == B + 2*b*Q
        # Choose the sign after inserting x. Check both choices on ties.
        estimates = []
        for tau in (-1, 1):
            if tau*after < 0:
                continue
            r = sorted(tau*h for h in v)
            g_new = sum(max(tau*(h+Q*(i == j)) for j, h in enumerate(v)) - r[-1]
                        for i in range(m)) - tau*Q
            assert g_new >= max(0, Q-r[-1]+r[-2])
            estimates.append(g_new)
        bonus += p*max(estimates)
        window += 2*abs(m*b-1)*Q*p*(-2*Q <= B <= 0)
        shift += p*sum(score(insert(k, j), w, n)[0]-old for j in range(m))
    assert direct == n*(shift+center)
    assert direct >= n*(gain-adverse)
    assert direct >= n*(bonus-window)
    # Finite movement, including the complete removal of the source.
    val = count_mean(w, n)
    slope = F(direct, m*Q**n)
    for factor in (1, 29, 100000):
        moved = tuple(m*factor*u+w[target]*delta for u, delta in zip(w, direction))
        assert min(moved) >= 0 and sum(moved) == m*factor*Q
        h = F(w[target], Q*factor)
        assert count_mean(moved, n) >= val+h*slope-(3*n*n-n)*h*h
    return slope/n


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
    print("Derivative and sign window", trials, "finite transfers", 3*trials)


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
    nested_signs()
    derivatives()
    exterior_tests()
    conditional_splits()
    print("All checks passed.")
