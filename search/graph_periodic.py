"""Finite checks for Periodic scores in graph products (Question 6).

The probability bounds and the asymptotic results are written proofs.
Use Python 3.10+ and the standard library with assertions enabled.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random


def subsets(t):
    x = t
    while x:
        yield x
        x = (x - 1) & t
    yield 0


def score(y, rows, shift=0):
    z = shift
    for i, row in enumerate(rows):
        z += (y >> i & 1) == row[z % len(row)]
    return z - shift


def matches(t, rows):
    return [tuple(int((t >> i & 1) == bit) for bit in row)
            for i, row in enumerate(rows)]


def update(t, coins, k, shift=0):
    f = [shift] * (k+1)
    for i, row in enumerate(coins):
        f = [s + int(row[s % len(row)] and
                     not (j and s == f[j-1] and t >> i & 1))
             for j, s in enumerate(f)]
    return tuple(s - shift for s in f)


def test_periods():
    count = order = 0
    for w, n in [(1, 5), (2, 4), (3, 3)]:
        for rows in product(list(product(range(2), repeat=w)), repeat=n):
            for shift in range(w):
                values = [score(t, rows, shift) for t in range(1 << n)]
                ordered = []
                for t in range(1 << n):
                    best = [min(values[u] for u in subsets(t) if (t-u).bit_count() <= j)
                            for j in range(n+1)]
                    assert tuple(best) == update(t, matches(t, rows), n, shift)
                    # Hold the match field fixed as opportunities change.
                    v = update(t, rows, n, shift)
                    ordered.append(v)
                    for i in range(n):
                        if t >> i & 1:
                            small = t - (1 << i)
                            assert abs(values[small] - values[t]) <= w
                            assert all(a <= b for a, b in zip(v, ordered[small]))
                            order += 1
                    count += 1
    print(count, "exact comparisons with deletion enumeration")
    print(order, "opportunity and sensitivity comparisons on cube edges")


def prefix_rows(s, main):
    n = 2*s + len(main)
    return [(1,)]*s + [tuple(int(3*z < s) for z in range(n))]*s + main


def test_prefix():
    rng = Random(6458)
    steps = prescriptions = 0
    for s, w, n in ((1, 1, 5), (2, 3, 4), (3, 2, 4), (4, 3, 4)):
        rows = prefix_rows(s, [tuple(rng.randrange(2) for _ in range(w)) for _ in range(n)])
        N = len(rows)
        values = [0] + [1+score(x, rows) for x in range(1, 1 << N)]
        for t in range(1 << N):
            p = Q(t.bit_count(), N)
            a = max(abs((t % (1 << i)).bit_count() - p*i) for i in range(2*s+1))
            cost = score(t, rows[:2*s])
            assert cost <= s + 9*a
            if p <= Q(1, 8) and a < Q(s, 12):
                assert cost <= Q(s, 3)
            for i in range(N):
                if t >> i & 1:
                    assert values[t ^ (1 << i)] <= values[t] + w
                    steps += 1
        for t in range(1, 1 << N):
            # Force a one on the first marked position, then one match at
            # each other mark by the score-table prescription.
            first = t & -t
            z, request = 0, first
            for i, row in enumerate(rows):
                if (t-first) >> i & 1:
                    request |= row[z % len(row)] << i
                    z += 1
            assert min(values[request | u] for u in subsets((1 << N) - 1 - t)) >= t.bit_count()
            prescriptions += 1
    print(steps, "single deletions with prefix")
    print(prescriptions, "modified-cost prescriptions, every extension checked")


def test_fixed_weight():
    tests = couplings = 0
    for n in range(2, 19):
        for k in range(n+1):
            p = Q(k, n)
            for t in range(n//2):
                for a in range(max(0, k-n+t), min(t, k)+1):
                    prob = Q(k-a, n-t)
                    old = n*(a-p*t)/(n-t)
                    nxt = [n*(a+b-p*(t+1))/(n-t-1) for b in (0, 1)]
                    assert (1-prob)*nxt[0]+prob*nxt[1] == old
                    assert max(abs(v-old) for v in nxt) <= 2
                    tests += 1
    # Conditional on the binomial size j, nested uniform sets have equally
    # likely outcomes. Count the joint law in both orders of sampling.
    for n in range(1, 29):
        for k, j in product(range(n+1), repeat=2):
            u, v = sorted((k, j))
            assert comb(n, u)*comb(n-u, v-u) == comb(n, v)*comb(v, u)
            assert Q(comb(n, j)*15**(n-j), 16**n)/comb(n, j) == Q(1, 16)**j*Q(15, 16)**(n-j)
            couplings += 1
    print(tests, "fixed-weight martingale transitions")
    print(couplings, "conditional nested-set laws")


def walk(n, x):
    height = last = 0
    for i in range(n+(n%2 == 0)):
        if height == 0:
            last = i
        height += 1 if (x >> i & 1) == int(height >= 0) else -1
    return height, last


def vc(n, family):
    return max(s.bit_count() for s in range(1 << n)
               if len({s & x for x in family}) == 1 << s.bit_count())


def test_walk():
    count = 0
    for n in range(1, 16):
        good = set()
        for t in range(1 << n):
            h, last = walk(n, t)
            if h < 0:
                good.add(t)
            else:
                assert t >> last & 1
                assert walk(n, t ^ (1 << last))[0] == -h
            count += 1
        if n <= 9:
            assert vc(n, good) <= n//2
    print(count, "fixed walk corrections, including even lengths")


def test_common_cap():
    # Four bits per group. Enumerate all products in a small set of
    # dimension-one families inside a common dimension-two family.
    n = 4
    common = [x for x in range(1 << n) if walk(n, x)[0] < 0]
    assert vc(n, common) == 2
    pool = [row for row in combinations(common, 4) if row[0] == 0 and vc(n, row) == 1]
    pool = pool[:6]
    assert len(pool) >= 3
    families = [set(x + (y << n) for x in a for y in b) for a, b in product(pool, repeat=2)]
    dims = Counter(vc(2*n, a | b) for a, b in combinations(families, 2))
    assert max(dims) <= 2*1 + (2-1)*(2-1)
    print(sum(dims.values()), "unions with common walk, dimension counts", sorted(dims.items()))


def test_slack():
    for i in range(1, 101):
        eps = Q(i, 10000)
        assert 1-8*eps >= (1-5*eps)**2 > 1-12*eps
        assert (1+3*eps)*(1-8*eps) < 1
    print(100, "rounding slack checks at rational parameters")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    test_periods()
    test_prefix()
    test_fixed_weight()
    test_walk()
    test_common_cap()
    test_slack()
    print("All checks passed.")

