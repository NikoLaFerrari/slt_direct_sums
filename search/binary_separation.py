#!/usr/bin/env python3
"""Exact finite checks for Identical binary curves and the largest ambiguity
under powers, COLT Question 2. Run with Python 3, no dependencies.
These checks do not prove the asymptotic thresholds or equality of all curves.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import prod, factorial
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions to run these checks")


def small(u, M):
    return max(u[:2]) < M//2 and not any(u[2:])


def table(m, d, k, M):
    # All indices in this script are zero-based, including the cut u.
    assert M >= 4 and M % 2 == 0 and k >= 2
    U = list(product(range(M), repeat=k))
    S = [u for u in U if small(u, M)]
    assert len(S) == (M//2)**2
    for a in product(range(m), repeat=d):
        for t, u in product([(0, 0), (1, 0), (1, 1)], U):
            yield "A", a, t, u
    for u in U:
        yield ("S" if u in S else "R"), (0,)*d, (0, 1), u


def queries(m, d, k, M):
    yield "empty", 0
    yield from (("o", j, i) for j in range(d) for i in range(m))
    yield "t", 0
    yield "t", 1
    yield from (("c", j, i) for j in range(k) for i in range(1, M))
    yield from (("z", u) for u in product(range(M), repeat=k) if small(u, M))
    yield from product("pqw", range(k), range(M))


def predict(x, h, large=True):
    family, a, t, u = h
    kind, j = x[:2]
    if kind == "empty":
        return 0
    if kind == "o":
        return int(a[j] == x[2])
    if kind == "t":
        return t[j]
    if kind == "c":
        return int(x[2] <= u[j])
    if kind == "z":
        return int(family == "R" or (family == "S" and u == j))
    if family != "R":
        return 0
    if kind == "p":
        return int(u[j] <= x[2])
    if kind == "q":
        return int(u[j] >= x[2])
    assert kind == "w"
    return int(large and u[j] == x[2])


def test_tables():
    rows, repl, separations = 0, 0, 0
    for args in [(3, 4, 2, 4), (3, 1, 3, 4), (4, 1, 2, 6)]:
        m, d, k, M = args
        cs = list(table(*args))
        xs = list(queries(*args))
        old, new = [{x: bytes(predict(x, c, mode) for c in cs)
                     for x in xs} for mode in [False, True]]
        assert set(old.values()) <= set(new.values())
        rows += len(xs)
        U = [("o", i, 0) for i in range(d)] + [("t", 0)] + [("c", j, 1) for j in range(k)]
        for a in old, new:
            assert len(set(zip(*(a[x] for x in U)))) == 2**(d+k+1)
            assert all(len(set(zip(a[x], a[y]))) < 4
                       for x in xs if x[0] == "o"
                       for y in xs if y[0] in ("empty", "p", "q", "w", "z"))
            if d >= 4:
                # Any list with no ordinary observations has <=4 M^k patterns.
                R = set(zip(*(a[x] for x in xs if x[0] != "o")))
                assert len(R) <= 4*M**k < 2**(d+k+2)
        # Exact set containment on every selected side of the U_1 argument.
        rs = [i for i, h in enumerate(cs) if h[0] == "R"]
        for x in xs:
            if x[0] != "w":
                continue
            _, j, i = x
            for b in rs:
                if new[x][b]:
                    continue
                replacement = ("p" if cs[b][3][j] > i else "q", j, i)
                r = old[replacement]
                assert r[b] == 0
                assert all(a <= e if h[0] == "R" else a == e
                           for h, a, e in zip(cs, new[x], r))
                repl += 1
        # The chosen ordinary alternatives can be any three, in any one slot.
        ordered = [x for x in xs if x[0] in ("c", "t")]
        for b, h in enumerate(cs):
            if h[0] == "A":
                continue
            for i, g in enumerate(cs):
                if i == b:
                    continue
                assert any(new[x][b] != new[x][i] for x in ordered)
                for j in range(d):
                    for cells in combinations(range(m), 3):
                        assert any(new["o", j, l][b] == new["o", j, l][i] for l in cells)
                        separations += 1
    print("Tables: input rows", rows, "allowed replacements", repl,
          "distinguished pairs and slot triples", separations)


def test_hall():
    # 8 tasks. Four blocks of two positions for each of two digits.
    # Use four disjoint matchings between {0,...,3} and {4,...,7}.
    M = 10
    array = [[(i if i < 4 else (i-4-j) % 4) for j in range(4)] for i in range(8)]
    def assignments(word):
        slots = [9]*8
        def rec(j):
            if j == 4:
                return True
            for i in range(8):
                if slots[i] == 9 and array[i][j] == (word >> (2*j)) & 3:
                    slots[i] = 5+j
                    if rec(j+1):
                        return True
                    slots[i] = 9
            return False
        assert rec(0)
        return slots
    choices = [assignments(w) for w in range(256)]
    @lru_cache(None)
    def mask(i, a, b, mode):
        h = ("R", (0,), (0, 1), (a, b))
        assert not small(h[3], M)
        z = 0
        for ell, j, bit in product(range(2), range(4), range(2)):
            x = ("w", ell, 5+j) if (array[i][j] >> bit) & 1 else ("empty", 0)
            z |= predict(x, h, mode) << (8*ell+2*j+bit)
        return z
    masks = []
    for mode in False, True:
        hits = set()
        for v, w in product(range(256), repeat=2):
            errors = 0
            for i, (a, b) in enumerate(zip(choices[v], choices[w])):
                errors |= mask(i, a, b, mode)
            assert errors == ((v | (w << 8)) if mode else 0)
            hits.add(errors)
        masks.append(len(hits))
    assert masks == [1, 65536]
    print("Patterns on 16 positions of an 8-fold product, F and G", masks)

def comps(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for r in comps(n-i, k-1):
                yield (i,)+r


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def multinomial(x, w):
    return (factorial(sum(x))//prod(map(factorial, x)))*prod(b**a for a, b in zip(x, w))


def test_derivative():
    # Keep weights integral. The direction has negative entry -m at the
    # external source, and +1 at all m destination rows. Compare a direct
    # derivative of the full probability polynomial to the insertion identity.
    args = (3, 1, 2, 4)
    m = args[0]
    cols = list(table(*args))
    rest = list(queries(*args))
    rng = Random(107)
    tally = Counter()
    for trial in range(13):
        n = 2+trial % 4
        ext = rng.choice([x for x in rest if x[0] in ("empty", "z", "p", "q", "w")])
        rows = [(("o", 0, i), 1) for i in range(m)] + [(ext, trial % 2)]
        rows += [(rng.choice(rest), rng.getrandbits(1)) for _ in range(2)]
        w = tuple(rng.randrange(0, 4) for _ in range(m))+(1+trial % 2, 2, 3)
        W = sum(w)
        direction = (1,)*m+(-m, 0, 0)
        data = []
        for j, h in enumerate(cols):
            for sign in (-1, 1):
                f = tuple(sign*int(predict(x, h) == y) for x, y in rows)
                data.append((f, -dot(f, direction), int(h[0] == "A"), sign, j))

        def add(x, i):
            return x[:i]+(x[i]+1,)+x[i+1:]

        @lru_cache(None)
        def best(x):
            dev = tuple(a*W-n*b for a, b in zip(x, w))
            # (score, centering derivative, A bit, sign, column)
            return max((dot(f, dev), dr, a, sign, j) for f, dr, a, sign, j in data)

        deriv = center = sample = bound = 0
        for x in comps(n, len(w)):
            wt = multinomial(x, w)
            dw = sum(direction[i]*x[i]*prod(b**(a-int(j == i))
                                           for j, (a, b) in enumerate(zip(x, w)))
                     for i in range(len(x)) if x[i])
            dw *= factorial(n)//prod(map(factorial, x))
            value, change = best(x)[:2]
            deriv += dw*value+wt*n*change
            center += wt*change
            tally["samples"] += 1
        for x in comps(n-1, len(w)):
            wt = multinomial(x, w)
            vals = tuple(best(add(x, i))[0] for i in range(m+1))
            sample += wt*(sum(vals[:m])-m*vals[m])
            dev = tuple(a*W-n*b for a, b in zip(x, w))
            psi, _, is_A, s, j = best(x)
            labels = [(dot(f, dev), a, sign, l) for f, dr, a, sign, l in data]
            close = [(a, sign, l) for score, a, sign, l in labels if psi-score <= 2*W]
            collision = int(len(close) >= 2 and any(a == 0 for a, sign, l in close))
            pm = {sg: max(v for v, a, sign, l in labels if a and sign == sg)
                  for sg in (-1, 1)}
            sign_tie = int(abs(pm[-1]-pm[1]) <= 2*W)
            tally["B close"] += collision
            tally["exact ties"] += int(sum(psi == t[0] for t in labels) > 1)
            g = 0
            if is_A:
                z = [sum(a*(2*y-1) for a, (u, y) in zip(dev, rows) if u == ("o", 0, i))
                     for i in range(m)]
                g = sum(max(s*(a+W*int(i == j)) for i, a in enumerate(z))
                        - max(s*a for a in z) for j in range(m)) - W*s
                hi, lo = sorted((s*a for a in z), reverse=True)[:2]
                assert g >= max(W-hi+lo, 0)
                tally["active gains"] += int(g > 0)
            bound += wt*(g-4*m*W*(sign_tie+collision))
        assert deriv == n*(sample+center)
        assert sample+center >= bound
        tally["laws"] += 1
    assert min(tally.values()) > 0
    print("Sample polynomials and insertion derivatives", dict(tally))


def test_bridges():
    # Exact covariance calculations for bridge restriction, conditionals,
    # splitting a labeled cell, and changing a mixing weight.
    count = 0
    for z in product(range(1, 4), repeat=5):
        tot = sum(z)
        p = [Q(t, tot) for t in z]
        q = sum(p[:2])
        def bridge(p, i, j):
            return int(i == j)*p[i]-p[i]*p[j]
        inside, outside = [a/q for a in p[:2]]+[Q(0)]*3, [Q(0)]*2+[a/(1-q) for a in p[2:]]
        for i, j in product(range(5), repeat=2):
            assert bridge(p, i, j) == q*bridge(inside, i, j)+(1-q)*bridge(outside, i, j) + \
                q*(1-q)*(inside[i]-outside[i])*(inside[j]-outside[j])
            if i >= 2 and j >= 2:
                # The shift of the outside bridge is -b P_o.
                assert bridge(p, i, j) == (1-q)*bridge(outside, i, j) + \
                    q*(1-q)*outside[i]*outside[j]
            if i < 2:
                for j0 in range(2):
                    ij = sum(bridge(p, i, l)*(int(l == j0)/p[l]+1/(1-q)) for l in range(2))
                    assert ij == int(i == j0)
            count += 1
        # Both labels at the first site split into halves.
        r = [p[0]/2, p[1]/2, p[0]/2, p[1]/2]+p[2:]
        a = [Q(i, 2) for i in (1, -1, -1, 1, 0, 0, 0)]
        cov = [sum(a[i]*bridge(r, i, j) for i in range(7)) for j in range(7)]
        assert dot(a, cov) == q/4
        assert cov[0]+cov[2] == cov[1]+cov[3] == 0 and not any(cov[4:])
    for signs in product([-1, 1], repeat=3):
        v = sorted(signs)
        if v[0] != v[1]:
            v.reverse()
        z = [v[0], v[1], -2*v[2], 0]
        assert max(z)+min(z)-sum(z) != 0
    print("Gaussian bridge cell pairs", count, "sign triples", 8)


def test_slopes():
    cases = 0
    for x, y, z in product(range(-7, 8), repeat=3):
        # Integer-scaled slopes of -1, 0, 1. Close means within 2.
        near = set()
        for i in range(-20, 21):
            a = sorted((x-i, y, z+i))
            if a[-1]-a[-2] <= 2:
                near.add(i)
        assert len(near) <= 15
        cases += 1
    print("Merged binomial intercept triples", cases)


if __name__ == "__main__":
    test_tables()
    test_hall()
    test_derivative()
    test_bridges()
    test_slopes()
    print("All finite tests passed. No assertion about a universal cutoff in m or d.")
