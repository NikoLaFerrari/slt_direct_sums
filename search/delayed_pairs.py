"""Independent finite tests for the delay theorem in ds_powers.pdf.

Uses Python 3 and the standard library. Run with assertions enabled.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import factorial
from matched_pairs import COLORS, EDGES, peel, project


def make(t):
    """Ordinary positions of each pair followed by the color."""
    groups = [[] for _ in range(t)]
    rows = {}
    for p in range(t):
        for z, edges in zip((t+p, p, (p+1) % t), COLORS):
            for e in edges:
                for x in EDGES[e-1]:
                    row = (0, 0)*p + (e, x) + (0, 0)*(t-p-1) + (z,)
                    groups[p].append(row)
                    rows[row] = p
    blanks = [(0, 0)*t + (z,) for z in range(t)]
    for row in blanks:
        rows[row] = None
    assert len(rows) == 25*t
    return rows, groups, blanks


def degree_core(rows):
    live = set(rows)
    while live:
        degree = Counter()
        for i in range(len(next(iter(live)))):
            count = Counter(row[:i]+row[i+1:] for row in live)
            degree.update(row for row in live if count[row[:i]+row[i+1:]] >= 2)
        new = {row for row in live if degree[row] >= 3}
        if new == live:
            return live
        live = new
    return live


def marginal(t):
    rows, _, _ = make(t)
    positions = range(2*t+1)
    assert peel(project(row, (0, 2*t)) for row in rows)
    for three in combinations(positions, 3):
        assert not peel(project(row, three) for row in rows)
    # Check every subset of coordinates, not only one-column deletions.
    assert degree_core(rows) == set(rows)
    tests = 0
    for length in range(3, len(positions)):
        for cols in combinations(positions, length):
            assert not degree_core(project(row, cols) for row in rows), cols
            tests += 1
    print(f"t={t}, {len(rows)} marginal rows, DS=2,"
          f" {tests:,} proper projections have no minimum-degree-three core")


def joint(t):
    r = 2*t-1
    where, groups, blanks = make(t)
    # Index actual one-input alternatives, with the original value included.
    neighbors = {}
    for i in range(2*t+1):
        lines = defaultdict(list)
        for row in where:
            lines[row[:i]+row[i+1:]].append(row)
        neighbors[i] = {row: fiber for fiber in lines.values() for row in fiber}

    def member(x):
        used, free = set(), set()
        for row in x:
            owner = where[row]
            if owner is None:
                free.add(row[-1])
            else:
                used.add(owner)
        return len(used) == t and len(free) == t-1

    # Each orbit under participant permutations has one representative
    # in which pair owners come first in order, then blanks by color.
    tests = 0
    count = 0
    for subset in combinations(blanks, t-1):
        for owners in product(*groups):
            x = owners + subset
            assert member(x)
            count += 1
            for i in range(2*t):
                assert any(x != y and member(y) for y in product(
                    *(neighbors[i][row] for row in x))), (i, x)
                tests += 1
            for j in range(r):
                assert any(row != x[j] and member(x[:j]+(row,)+x[j+1:])
                           for row in neighbors[2*t][x[j]]), (j, x)
                tests += 1
    assert count == t*24**t and tests == count*(2*r+1)
    print(f"r={r}, {2*r+1} positions, {count*factorial(r):,} joint rows,"
          f" {count:,} orbits, {tests:,} representative move tests")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    for t in (2, 3, 4):
        marginal(t)
    for t in (2, 3):
        joint(t)
