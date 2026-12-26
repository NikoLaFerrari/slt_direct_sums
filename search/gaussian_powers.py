#!/usr/bin/env python3
"""Finite tests for Leading constants for uniform convergence of powers.
Uses exact counts and rational arithmetic, including Gaussian covariances.
The asymptotic statements and the CLT bound are analytic results.
"""
from fractions import Fraction as Q
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Enable assertions to run these checks")


def words(l):
    return list(product((0, 1), repeat=l))


def classes():
    # Test the one-sample expectation at all 8 heavy-row laws.
    W = words(3)
    complement = lambda h: tuple(1-x for x in h)
    observed = {}
    n = 0
    for mask in range(1, 1 << len(W)):
        A = [h for j, h in enumerate(W) if (mask >> j) & 1]
        closure = frozenset(A + [complement(h) for h in A])
        sig = []
        for v in W:
            y = (v[0], 1-v[1], 1-v[2])
            weights = (18, 1, 1)
            rows = [[int(bit == lab) for bit, lab in zip(h, y)] for h in A]
            totals = [sum(w*a for w, a in zip(weights, row)) for row in rows]
            value = sum(w*max(abs(20*row[i]-tot) for row, tot in zip(rows, totals))
                        for i, w in enumerate(weights))
            assert (value >= 72) == (v in closure)
            sig.append(value)
            n += 1
        assert observed.setdefault(closure, sig) == sig
    assert len(set(map(tuple, observed.values()))) == len(observed) == 15
    print("Heavy-row expectations", n, "complement closures", len(observed))


def parity():
    C = [h for h in words(3) if sum(h) % 2 == 0]
    H = [h for h in words(3) if h[0] == 0]
    assert len(C) == len(H) == 4
    for i, y in product(range(3), range(2)):
        A = [h for h in C if h[i] == y]
        assert len(A) == 2 and all((A[0][j] == A[1][j]) == (i == j) for j in range(3))
    pairs = 0
    for r in range(2, 8):
        def dist(x, y):
            return sum(a != b for a, b in zip(x, y))
        zero = (0,)*r
        # The input and label symmetries of C move any anchor to 0.
        neighbors = []
        for u in product(range(3), repeat=r):
            agreements = [sum(h[a] == 0 for h in C if h[0] == 0) for a in u]
            prob = Q(1)
            for x in agreements:
                prob *= Q(x, 2)
            assert (prob == Q(1, 2)) == (dist(u, zero) == 1)
            if prob == Q(1, 2):
                neighbors.append(u)
        for v, w in combinations(neighbors, 2):
            assert (dist(v, w) == 1) == any(a and b for a, b in zip(v, w))
            if dist(v, w) == 1:
                assert len([z for z in neighbors if dist(v, z) == 1]) == 1
            pairs += 1
        # Construct the lower-bound lists. Evaluate their success patterns.
        for A, bits in [(C, 1), (H, 2)]:
            anchored = [h for h in A if h[0] == 0]
            tests = [tuple(i if k == j else 0 for k in range(r))
                     for j in range(r) for i in range(1, bits+1)]
            if r <= 5:
                patterns = {tuple(all(h[j][t] == 0 for j, t in enumerate(x)) for x in tests)
                            for h in product(anchored, repeat=r)}
                assert len(patterns) == 2**(bits*r)
    assert len(set(C) | {(1, 1, 1)}) < 8
    print("Parity-neighbor pairs", pairs, "power dimensions checked by construction through r=5")


def reduction():
    total = 0
    for m, r in [(1, 3), (2, 3), (3, 2)]:
        for inputs in product(range(m+1), repeat=r):
            which = [i*m+max(t-1, 0) for i, t in enumerate(inputs)]
            expanded = [int(j//m < r and inputs[j//m] == 1+j % m) for j in range(m*r)]
            for y in words(r):
                labels = [0]*(m*r)
                for i, j in enumerate(which):
                    labels[j] = y[i]
                for h in words(m*r):
                    outputs = [h[j] if x else 0 for j, x in enumerate(expanded)]
                    decoded = [outputs[j] for j in which]
                    truth = [h[i*m+t-1] if t else 0 for i, t in enumerate(inputs)]
                    assert truth == decoded
                    assert (outputs == labels) == (tuple(truth) == y)
                    total += 1
    print("Single free input to multiple bit records", total)


def covariance():
    # A row drawn on block 1 or 2 is extended by the other anchor.
    count = 0
    for a, b, mass in product(range(1, 4), range(1, 4), range(1, 6)):
        w = Q(mass, 6)
        P = [Q(1, 2), Q(1, 2)]
        R = [Q(a, a+b), Q(b, a+b)]
        p = [w*z for z in P]+[(1-w)*z for z in R]
        def cov(law, x, y):
            return sum(q*i*j for q, i, j in zip(law, x, y))
        for x, y in product(words(4), repeat=2):
            assert cov(p, x, y) == w*cov(P, x[:2], y[:2])+(1-w)*cov(R, x[2:], y[2:])
            count += 1
    print("Gaussian block covariance identities", count)


def counts():
    # A projected equality factor has at most r private coordinates.
    count = 0
    for r in range(1, 4):
        names = list(product(range(3), repeat=r))
        masks = []
        for z in product(range(-1, 3), repeat=r):
            masks.append(sum((1 << j) for j, w in enumerate(names)
                             if all(a < 0 or a == b for a, b in zip(z, w))))
        for chosen in combinations(masks, r+1):
            all_ok = (1 << len(names))-1
            for m in chosen:
                all_ok &= m
            if all_ok:
                private = []
                for i, m in enumerate(chosen):
                    other = (1 << len(names))-1
                    for j, u in enumerate(chosen):
                        if j != i:
                            other &= u
                    private.append(bool(other & ~m))
                assert not all(private)
            count += 1
    print("Equality-only lists of r+1 tests", count)


if __name__ == "__main__":
    classes()
    parity()
    reduction()
    covariance()
    counts()
    print("All exact checks passed.")
