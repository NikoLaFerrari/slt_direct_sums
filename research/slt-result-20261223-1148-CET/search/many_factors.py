"""Direct check of the DS=2 power construction on two or three factors.

Uses only Python's standard library. The entire joint witness is expanded.
Run from any directory with python many_factors.py.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, perm

# The third and sixth edges are parallel, with distinct names.
GRAPH = ((0, 1), (0, 2), (1, 3), (2, 3), (1, 2), (1, 3))
COLORS = ((0, 1, 2, 3), (0, 3, 4, 5), (1, 2, 4, 5))


def peel(rows):
    """Return all rows left after deletion of singleton lines."""
    remaining = set(rows)
    width = len(next(iter(remaining)))
    while remaining:
        old = len(remaining)
        for i in range(width):
            counts = Counter(row[:i]+row[i+1:] for row in remaining)
            remaining = {row for row in remaining if counts[row[:i]+row[i+1:]] > 1}
        if len(remaining) == old:
            break
    return remaining


def marginal(r):
    """Index the marginal rows by occupied tag and slot, or None."""
    groups = {}
    ordinary = (None,) * (2*r-1)

    def put(p, q, row):
        groups.setdefault((p, q), set()).add(row)

    for z, edges in enumerate(COLORS):
        put(None, None, ordinary + (z,))
        for e, p in product(edges, range(r)):
            if 0 in GRAPH[e]:
                a = list(ordinary)
                a[p] = (e, None)
                put(p, None, tuple(a)+(z,))
            for q, x in product(range(r-1), GRAPH[e]):
                if x:
                    a = list(ordinary)
                    a[p] = (e, None if 0 in GRAPH[e] else q)
                    a[r+q] = (p, x)
                    put(p, q, tuple(a)+(z,))
    return groups


def assignments(r):
    """All partial injections for tag owners and active slots."""
    for k in (r-1, r):
        for owners in combinations(range(r), k):
            for tags in permutations(range(r), k):
                a = dict(zip(owners, tags))
                for j in range(min(k, r-1)+1):
                    for active in combinations(owners, j):
                        for slots in permutations(range(r-1), j):
                            b = dict(zip(active, slots))
                            yield tuple((a.get(i), b.get(i)) for i in range(r))


def explicit_witness(r, groups):
    for status in assignments(r):
        for rows in product(*(groups[key] for key in status)):
            # One tuple of joint labels per ordinary position. The r private
            # colors stand alone, with opposite constant entries suppressed.
            cols = tuple(zip(*rows))
            yield cols[:-1] + cols[-1]


def cardinality(r):
    return sum(comb(r, k)*perm(r, k)*3**(r-k)*comb(k, j)*perm(r-1, j)
               * 4**(k-j)*20**j
               for k in (r-1, r) for j in range(min(k, r-1)+1))


def verify(r):
    groups = marginal(r)
    table = set().union(*groups.values())
    assert len(table) == 3 + 4*r + 20*r*(r-1)
    # The one additional constant input can be ignored in all projections.
    assert any(peel((row[i], row[j]) for row in table)
               for i, j in combinations(range(2*r), 2))
    triples = list(combinations(range(2*r), 3))
    for subset in triples:
        assert not peel(tuple(row[i] for i in subset) for row in table), subset
    print(f"{r} factors, {len(table)} marginal rows, dimension 2,"
          f" all {len(triples)} triple projections empty")
    witness = set(explicit_witness(r, groups))
    assert len(witness) == cardinality(r)
    assert all(len(row) == 3*r-1 for row in witness)
    assert peel(witness) == witness
    print(f"  {len(witness)} joint rows, {3*r-1} positions,"
          f" {len(witness)*(3*r-1)} row-position tests passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify(2)
    verify(3)

