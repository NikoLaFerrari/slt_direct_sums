#!/usr/bin/env python3
"""Exact finite checks for Limit sets for direct sums at a fixed input law.

Run python3 -B search/fixed_limit_sets.py from the project directory.
The graph check uses the companion fixed_oscillation.py in this directory.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from fixed_oscillation import anchor


def atomic():
    count = 0
    for a in ((4, 3, 2, 1), (12, 4, 2, 1, 1), (11, 6, 5, 4, 3, 1)):
        d = [Q(t, sum(a)) for t in a]
        for j in range(len(d)-2, len(d)+1):
            delta = max(sum(d[j:]), Q(1, 80))
            for p in (Q(1, 3), Q(1, 2), Q(2, 3), Q(4, 5)):
                if 2*delta >= p:
                    continue
                tau = sum(z for z in d if z <= 2*delta)
                for n in range(1, 5):
                    bad = Q(0)
                    for data in product(range(len(d)), repeat=n):
                        known = set(data)
                        v = sum(d[i] for i in known)
                        if v < p-2*delta:
                            bad += prod(d[i] for i in data)
                        elif v <= p:
                            continuation = sum(z for i, z in enumerate(d)
                                               if i in known or v+z <= p)
                            assert continuation <= p+tau
                        count += 1
                    assert bad <= (2**j)*(p-delta)**n
    print("Atomic histories:", count)


def vector_checks():
    arrays = priors = count = 0
    for L, d, upto in [(2, 2, 5), (2, 3, 4), (3, 2, 4), (5, 2, 3), (3, 3, 3)]:
        vec = list(product(range(L), repeat=d))
        def evaluate(z, w):
            return sum(a*b for a,b in zip(z,w)) % L
        form = [[evaluate(z, w) for w in vec] for z in vec]
        for n in range(1, upto+1):
            failures = 0
            for instance in product(range(len(vec)), repeat=n):
                # Compute every observational equivalence class directly.
                classes = {}
                for w in range(len(vec)):
                    labels = tuple(form[z][w] for z in instance)
                    classes.setdefault(labels, []).append(w)
                v = len(classes)
                assert len(set(map(len, classes.values()))) == 1
                failures += v < len(vec)
                if n < d:
                    assert v*L <= len(vec)
                    for group in classes.values():
                        correct = 0
                        for row in form:
                            hits = [0]*L
                            for w in group:
                                hits[row[w]] += 1
                            correct += max(hits)
                        assert L*correct <= 2*len(vec)*len(group)
                        priors += 1
                arrays += 1
            if n >= d:
                assert failures*(L-1)*L**(n-d) <= len(vec)**n
                count += 1
    print("Direction arrays, posterior tests, rank tails:", arrays, priors, count)


def envelope():
    # The chord 2^x <= 1+x, 0<=x<=1, and its reciprocal lower bound
    # are used to keep the threshold comparisons rational.
    c, b, e = Q(4, 5), Q(194, 100), Q(199*18, 200*17)
    assert c*Q(99, 100)*(b+2) > e+2 and c*Q(99, 100)*(b+1) > 2
    assert Q(1, 99) < Q(1, 2)*(1-2/(b+2))  # log 2 > 1/2
    assert Q(99, 100)*(b+1+Q(1, 10000)) <= b+1
    for j in range(1, 8):
        x = 10**(6*2**(j-1))
        assert (1-Q(1, x-1))*c*(b+2*(1-Q(1, x))) > Q(31, 10)
        assert b+1+Q(1, x) < 3
        assert Q(4, 100*x**2) < Q(1, 10*x*x)
    # Discrete root-order tests at transitions and ordinary steps using
    # rational lower and upper enclosures with a common dyadic mesh.
    def bounds(n, top):
        denom = 1 << 42
        lo, hi = denom, 2*denom
        target = 1 << (42*top+n)
        while lo+1 < hi:
            mid = (lo+hi)//2
            if mid**top <= target:
                lo = mid
            else:
                hi = mid
        return Q(lo, denom), Q(hi, denom)
    total = 0
    for N in (120, 173, 211):
        for m in (c, Q(9, 10), Q(1)):
            for special in (m, Q(1)):
                prev = None
                for n in range(100, N+3):
                    top = N if n < N else 20*N
                    low, high = bounds(n, top)
                    factor = (special if n == N else m)*Q(n-1, n)
                    a, z = (b+low)*factor, (b+high)*factor
                    assert a > e+high and z < b+low-Q(1, 10*n*n)
                    if prev is not None:
                        assert prev**n >= z**(n-1)
                        total += 1
                    prev = a
    print("Root-order comparisons and separated thresholds:", total, 7)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    atomic()
    for k in range(2, 43):
        anchor(k)
    print("Graph parameters:", 41)
    vector_checks()
    envelope()
    print("All checks passed.")

