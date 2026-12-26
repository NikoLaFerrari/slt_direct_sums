"""Small independent checks for When must a product decoder couple its queries?

Run with assertions enabled. Uses only Python's standard library.
"""
from itertools import combinations, product
from math import prod


def subsets(items):
    items = tuple(items)
    for t in range(len(items) + 1):
        for part in combinations(items, t):
            yield frozenset(part)


def vote(width, ballots, cells, second_labels):
    # cells[x] is the original list at (x,z) for a fixed z
    yes = {v for v in second_labels if
           2 * (width + 1) * sum(not all((u, v) in cells[x] for u in T)
                                 for x, T in ballots) <= len(ballots)}
    assert 0 in yes
    assert any(set(product(T, yes)) <= cells[x] for x, T in ballots)
    assert len(yes) * len(ballots[0][1]) <= width
    return yes


def grids():
    # Permute the two alphabets at each input so that truth is (0,0).
    # With two columns success iff some candidate covers both columns:
    # each failure has probability < 1/2, so the two misses cannot cover all.
    menus = [L for L in subsets(product(range(2), repeat=2)) if (0, 0) in L]
    count = 0
    for A, B, C, D in product(menus, repeat=4):
        grid = ((A, B), (C, D))
        width = max(map(len, (A, B, C, D)))
        probes = [{u for u in range(2) if (u, 0) in L & M} for L, M in grid]
        assert all(0 in T for T in probes)
        possible = [(x, T) for x in range(2) for T in subsets(range(2))
                    if 0 in T and all(set(product(T, [0])) <= L for L in grid[x])]
        t = max(len(T) for x, T in possible)
        assert max(map(len, probes)) == t
        ballots = [(x, T) for x, T in possible if len(T) == t]
        for cells in zip(*grid):
            vote(width, ballots, cells, range(2))
        count += 1
    print(count, "binary training grids with every truth-preserving list")


def dispersed_ballots():
    # Every candidate misses one true column, and every column has one miss.
    # No single candidate succeeds, yet the vote covers the correct labels.
    count = 0
    for t in range(2, 6):
        for s in range(1, 5):
            width = t * s
            n = 4 * (width + 1)
            ballots = [(x, tuple(range(t))) for x in range(n)]
            common = set(product(range(t), range(s)))
            for z in range(n):
                cells = [common] * n
                cells[z] = common - {(t - 1, 0)}
                assert vote(width, ballots, cells, range(s+1)) == set(range(s))
                count += 1
    print(count, "votes where each individual candidate has a miss")


def binary_identity():
    count = 0
    for x, z, i, j in product(range(2), repeat=4):
        if (x, z) == (i, j):
            continue
        L = set(product(range(2), repeat=2)) - {(i, j)}
        assert all((u, z) in L for u in range(2)) == bool(j ^ z)
        assert all((x, v) in L for v in range(2)) == bool(i ^ x)
        count += 1
    print(count, "excluded-pair and true-label combinations")


def repetitions():
    count = 0
    # Compare every type-preserving map against the maximum side per type.
    for a, b, c, d in product(range(1, 5), repeat=4):
        for i, j in product(range(4), repeat=2):
            cap = max(prod(sides) for sides in product(*([(a, b)]*i + [(c, d)]*j)))
            assert cap == max(a, b)**i * max(c, d)**j
            count += 1
    print(count, "repeated assignment maxima")


def pair_spectra():
    # Enumerate allowable alphabets and ordinary word witnesses separately.
    count = 0
    sizes = {}
    for a, b in product(range(1, 5), repeat=2):
        sizes[a, b] = {len(D) for D in subsets(product(range(a), range(b))) if D}
    for a, b in product(range(1, 5), repeat=2):
        for h, ell in product(range(1, a+1), range(1, b+1)):
            bases = list(product(range(h, a+1), range(ell, b+1)))
            found = set()
            for v in range(1, a*b+1):
                allowed = [(x, y) for x, y in bases if x*y <= v]
                if not allowed or tuple(map(max, zip(*allowed))) != (a, b):
                    continue
                if max(x*y for x, y in allowed) != v:
                    continue
                for x, y in allowed:
                    for w in sizes[x, y]:
                        if a * ell <= w and h * b <= w:
                            found.add((w, v))
            target = {(w, x*y) for x, y in bases
                      for w in range(max(a*ell, h*b), x*y+1)}
            assert found == target
            if (a, b, h, ell) == (2, 2, 1, 1):
                assert found == {(2, 2), (2, 4), (3, 4), (4, 4)}
            count += 1
    print(count, "joint two-task spectra checked against word enumeration")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    grids()
    dispersed_ballots()
    binary_identity()
    repetitions()
    pair_spectra()
    print("All checks passed.")

