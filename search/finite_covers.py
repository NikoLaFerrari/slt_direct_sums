"""Checks for finite_covers.tex. Python 3, standard library only.

Run with assertions enabled. The grid tests use actual total concepts whose
support is a set of a-1 inputs carrying distinct positive labels. Every
a-set can see all a labels, hence chi_(a-1) = ceil(domain size/(a-1)).
"""
from collections import defaultdict
from itertools import combinations, product
from random import Random


def buckets(values):
    result = defaultdict(list)
    for i, v in enumerate(values):
        result[v].append(i)
    return list(result.values())


def saturated(n, width, witnesses):
    """Put all labels on the requested positions and zero elsewhere."""
    assert len(set(witnesses)) == width
    f = [0]*n
    for j, i in enumerate(witnesses[:-1], 1):
        f[i] = j
    assert {f[i] for i in witnesses} == set(range(width))
    return f


def test_grid(grid, a, b, p):
    n, m = len(grid), len(grid[0])
    assert n > (a-1)*p**(p+1) and m > (b-1)*p*2**p
    # Columns in V have the same colors somewhere. They need not occur
    # on the same row of the grid.
    V = max(buckets(frozenset(v) for v in zip(*grid)), key=len)
    assert len(V) > (b-1)*p
    selected = V[:p+1]
    U = max(buckets(tuple(row[y] for y in selected) for row in grid), key=len)
    assert len(U) >= a
    f = saturated(n, a, U[:a])
    y, z = next((y, z) for y, z in combinations(selected, 2)
                if grid[U[0]][y] == grid[U[0]][z])
    g = saturated(m, b, [y, z]+[v for v in V if v not in (y,z)][:b-2])
    color = grid[U[0]][y]
    hits = {(f[i], g[j]) for i in range(n) for j in range(m) if grid[i][j] == color}
    assert g[y] != g[z] and len(hits) >= 2*a+b-2
    return len(hits)


def grids():
    rng = Random(20261224)
    tries = 0
    for p in (1, 2, 3):
        for a, b in product(range(2, 6), repeat=2):
            n, m = (a-1)*p**(p+1)+1, (b-1)*p*2**p+1
            for _ in range(10):
                # Include columns with a common, sparse, rare color.
                grid = [[rng.randrange(p) for _ in range(m)] for _ in range(n)]
                test_grid(grid, a, b, p)
                for j in range(m):
                    for i in range(n):
                        grid[i][j] = rng.randrange(max(1, p-1))
                    grid[rng.randrange(n)][j] = p-1
                test_grid(grid, a, b, p)
                tries += 2
    print(tries, "two-class grid tests with actual labelings")


def lower(a, b):
    return max(a, b) if min(a, b) == 1 else a+b+max(a, b)-2


def spectra():
    checks = pair_counts = 0
    for a in range(2, 21):
        for b in range(2, a+1):
            x, y = a-1, b-1
            base = {(i+1, 1+i % y) for i in range(x)}
            remaining = sorted(set(product(range(1, x+1), range(1, y+1)))-base)
            for w in range(lower(a,b), a*b+1):
                diagram = base | set(remaining[:w-1-x-y-len(base)])
                erased = {(u*keep_u, v*keep_v) for u, v in diagram
                          for keep_u, keep_v in product(range(2), repeat=2)}
                assert len(erased) == w
                assert len({u for u,v in erased}) == a
                assert len({v for u,v in erased}) == b
                checks += 1
            spectrum = {w for i in range(1, a+1) for j in range(1, b+1)
                        for w in range(max(a,lower(i,j)), i*j+1)}
            expected = {a} | set(range(a+(a%2), 2*a+1, 2))
            if b >= 3:
                expected |= set(range(max(a, 7), a*b+1))
            assert spectrum == expected
            if (a,b) == (3,3):
                assert sorted(spectrum) == [3,4,6,7,8,9]
            pair_counts += 1
    print(checks, "diagram costs and", pair_counts, "pair spectra")


def mixed():
    trials = 0
    for r in range(1, 8):
        for widths in product(range(2, 5), repeat=r):
            ordered = sorted(widths, reverse=True)
            z = ordered[0]
            for a in ordered[1:]:
                z = 2*z+a-2
            by_sets = 1+sum(max(widths[j] for j in S)-1 for k in range(1, r+1)
                            for S in combinations(range(r), k))
            formula = 1+sum((a-1)*2**(r-i-1) for i, a in enumerate(ordered))
            assert formula == by_sets == z
            if len(set(widths)) == 1:
                assert z == 1+(2**r-1)*(ordered[0]-1)
            trials += 1
    print(trials, "mixed product recurrences")


def tournaments():
    total = 0
    for size in range(1, 7):
        edges = list(combinations(range(size), 2))
        points = set(range(size))
        for orientations in product(range(2), repeat=len(edges)):
            reach = [{j} for j in points]
            for (j, k), flag in zip(edges, orientations):
                if flag:
                    j, k = k, j
                reach[j].add(k)
            largest = max(map(len, reach))
            for out in reach:
                if len(out) == largest:
                    assert set.union(*(reach[j] for j in out)) == points
            total += 1
    print(total, "tournaments including all maximum outdegree ties")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    grids()
    spectra()
    mixed()
    tournaments()
    print("All checks passed.")

