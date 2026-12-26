"""Independent checks for the fixed-alphabet example in ds_powers.pdf.

Python 3, standard library only. Run with assertions enabled.
The square test covers every possible pairing after the reduction to
two complete pairs plus the color on each side.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial

# Edge numbers start at 1. A blank entry is 0.
EDGES = ((0, 1), (0, 2), (1, 3), (2, 3), (1, 2), (1, 3))
COLORS = ((1, 2, 3, 4), (1, 4, 5, 6), (2, 3, 5, 6))


def make_table(t):
    """Output coordinates in the order color, tag1, slot1, tag2, slot2, ..."""
    groups = [[] for _ in range(t + 1)]
    for z, edges in enumerate(COLORS):
        groups[0].append((z,) + (0,) * (2*t))
        for p in range(t):
            for e in edges:
                for x in EDGES[e-1]:
                    groups[p+1].append((z,) + (0, 0)*p + (e, x) + (0, 0)*(t-p-1))
    rows = {r for group in groups for r in group}
    assert len(rows) == 3 + 24*t
    assert {x for r in rows for x in r} == set(range(7))
    return rows, groups


def project(row, cols):
    return tuple(row[i] for i in cols)


def has_moves(rows, i):
    counts = Counter(row[:i]+row[i+1:] for row in rows)
    return {row for row in rows if counts[row[:i]+row[i+1:]] > 1}


def peel(rows):
    live = set(rows)
    width = len(next(iter(live)))
    while live:
        old = len(live)
        for i in range(width):
            live = has_moves(live, i)
        if old == len(live):
            break
    return live


def marginal(t):
    rows, _ = make_table(t)
    cols = range(2*t + 1)
    assert peel(project(row, (0, 1)) for row in rows)
    triples = list(combinations(cols, 3))
    for three in triples:
        assert not peel(project(row, three) for row in rows)
    print(f"{t} pairs, {len(rows)} rows, {len(triples)} triple projections empty")


def square():
    rows, _ = make_table(2)
    tested = 0
    for order in permutations(range(5)):
        other = [project(r, order) for r in rows]
        # Base 7 encodes each ordered pair of labels without collisions.
        def pack(x, y):
            return tuple(7*a+b for a, b in zip(x, y))
        assert not peel(pack(x, y) for x in rows for y in other), order
        tested += 1
    print(f"Square, {tested} alignments, {tested*len(rows)**2:,} rows before peeling")


def joint(r):
    _, groups = make_table(r-1)
    # Each pair has a distinct owner. The remaining participant is blank.
    witness = set()
    for permutation in permutations(range(r)):
        for chosen in product(*(groups[i] for i in permutation)):
            ordinary = tuple(zip(*(row[1:] for row in chosen)))
            # At the private color positions the other entries are constant.
            witness.add(ordinary + tuple(row[0] for row in chosen))
    assert len(witness) == factorial(r)*3*24**(r-1)
    assert all(len(row) == 3*r-2 for row in witness)
    for i in range(3*r-2):
        assert has_moves(witness, i) == witness
    print(f"{r} copies, {3*r-2} positions, {len(witness):,} rows,"
          f" {len(witness)*(3*r-2):,} move tests")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    for t in (1, 2, 5):
        marginal(t)
    for r in (2, 3):
        joint(r)
    square()
