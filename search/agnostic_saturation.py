#!/usr/bin/env python3
"""Finite checks for Agnostic excess risk near one. Only the standard library.

The asymptotic statements and the concentration arguments have written proofs.
Run python3 -B search/agnostic_saturation.py from the project root.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod
from operator import or_

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def law(weights):
    return {i: Q(w, sum(weights)) for i, w in enumerate(weights) if w}


def union_law(p, n):
    d = {0: Q(1)}
    for _ in range(n):
        nxt = Counter()
        for x, u in d.items():
            for y, v in p.items():
                nxt[x | y] += u*v
        d = nxt
    return d


def score(p, n, a):
    return sum(u*v*a**((t & ~s).bit_count())
               for s, u in union_law(p, n).items() for t, v in p.items())


def independent_score(p, n, a):
    # This expression enumerates the ordered samples without the union recurrence.
    return sum(p[t] * prod(p[i] for i in train)
               * a**((t & ~reduce(or_, train, 0)).bit_count())
               for t, *train in product(p, repeat=n+1))


def basic():
    checked = 0
    for w in product(range(3), repeat=4):
        if not sum(w):
            continue
        p = law(w)
        for n in range(1, 4):
            for a in (Q(0), Q(1, 2), Q(1, 3)):
                x = score(p, n, a)
                assert x == independent_score(p, n, a)
                assert x**n >= Q(1, 4)
                if n == 1 and a == 0:
                    assert x >= Q(1, 2) or 0 in p
                assert x <= score(p, n+1, a)
                checked += 1
    print("Ordered samples, union law, entropy lower bound and monotonicity", checked)


def levels():
    tests = 0
    for r in range(1, 9):
        for k in range(1, r+1):
            p = law([int(x.bit_count() == k) for x in range(1 << r)])
            for n in range(1, 5):
                d = union_law(p, n)
                t = (1 << k) - 1
                for a in [Q(0), Q(1, 2), Q(1, 4)]:
                    b = 1-a
                    direct = sum(u*a**((t & ~s).bit_count()) for s, u in d.items())
                    # Inclusion-exclusion over missed test coordinates.
                    ie = sum(comb(k, j)*(-b)**j*(Q(comb(r-j, k), comb(r, k))**n)
                             for j in range(k+1))
                    assert ie == direct <= (1-b*(1-Q(k, r))**n)**k
                    if n == 1 and a == Q(1, 4):
                        assert direct >= Q(3, 4)**r
                    tests += 1
    print("Level laws checked by inclusion-exclusion", tests)


def conditioning():
    # Use B on two-bit blocks. Train rows each use a uniform order of a
    # prescribed block multiset. Test order fixed by permutation invariance.
    tests = 0
    for blocks in [(0, 1, 2), (1, 1, 2, 3), (0, 2, 3, 3)]:
        k = len(blocks)
        seq = sorted(set(permutations(blocks)))
        def pack(row):
            return sum(x << (2*i) for i, x in enumerate(row))
        fixed = pack(blocks)
        pi = {pack(s): Q(1, len(seq)) for s in seq}
        for n, a in product((1, 2, 3), (Q(0), Q(1, 3), Q(1, 2))):
            actual = sum(p*a**((fixed & ~x).bit_count())
                         for x, p in union_law(pi, n).items())
            for w in [(1, 1, 1, 1), (12, 4, 3, 1), (2, 3, 4, 5)]:
                B = law(w)
                type_prob = len(seq)*prod(B[x] for x in blocks)
                d = union_law(B, n)
                H = [sum(p*a**((i & ~x).bit_count()) for x, p in d.items())
                     for i in range(4)]
                assert type_prob**n * actual <= prod(H[x] for x in blocks)
                tests += 1
    print("Block conditioning inequalities", tests)


def influence():
    # Fixed outside rows with a finite random count of rows containing i.
    # Check K_N-K_{-j} and the count-one bias via independent forced draws.
    local = bias = 0
    for n in (1, 2, 3):
        for t in range(1, 8):
            for rows in product(range(8), repeat=n):
                covered = reduce(or_, rows, 0)
                for a in [Q(0), Q(1, 2), Q(1, 3)]:
                    k = a**((t & ~covered).bit_count())
                    delta = sum(k-a**((t & ~reduce(or_, rows[:j]+rows[j+1:], 0)).bit_count())
                                for j in range(n))
                    single = sum(sum(bool(y & b) for y in rows) == 1
                                 for b in (1, 2, 4) if b & t)
                    assert 0 <= delta <= k * single
                    local += 1
    counts = [Q(8), Q(12), Q(9), Q(5), Q(2)]
    for outside, t, a in product((0, 2, 4, 6), (1, 3, 5, 7), (Q(0), Q(1, 2))):
        for w in [(1, 2, 3, 4), (7, 1, 0, 1)]:
            p = {2*x+1: u for x, u in law(w).items()}
            g = [sum(u*a**((t & ~(s | outside)).bit_count())
                     for s, u in union_law(p, i).items()) for i in range(len(counts))]
            assert g == sorted(g)
            assert g[1] * sum(counts[1:]) <= sum(u*v for u, v in zip(g, counts))
            bias += 1
    print("Single-record deletion inequalities and tilted count checks", local, bias)


def selection():
    additions = cases = 0
    for r, max_items in [(2, 6), (3, 3)]:
        records = [(s, y) for s in range(1 << r) for y in range(1 << r) if y & ~s == 0]
        words = range(1 << r)
        good = [i for i, (_, y) in enumerate(records) if y == 0]
        accepted = [set(i for i, (s, y) in enumerate(records) if w & s == y)
                    for w in words]
        def choose(data):
            counts = Counter(data)
            # Maximizing occurrences compatible with each possible completion
            # implements exact maximum cardinality and lexicographic ties.
            chosen = max((sum(counts[i] for i in a),
                          tuple(counts[i] if i in a else 0 for i in range(len(records))))
                         for a in accepted)[1]
            return tuple(i for i in data if chosen[i] and i not in good)
        for length in range(max_items+1):
            for data in combinations_with_replacement(range(len(records)), length):
                selected = choose(data)
                conflict = reduce(or_, (records[i][1] for i in selected), 0)
                rejected = sum(bool(records[i][0] & conflict) for i in data if i in good)
                assert rejected <= len(selected)
                for j in good:
                    if not records[j][0] & conflict:
                        assert choose(data + (j,)) == selected
                        additions += 1
                cases += 1
    print("Consistent-subset choices and compatible additions", cases, additions)


if __name__ == "__main__":
    basic()
    levels()
    conditioning()
    influence()
    selection()
    print("All checks passed.")

