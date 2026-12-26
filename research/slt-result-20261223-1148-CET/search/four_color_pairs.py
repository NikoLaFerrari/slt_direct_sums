"""Direct checks of the four-color example for twelfth powers.

The original three-color code offsets red labels by three. We use four.
No external packages are required. Run with assertions enabled.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from matched_pairs import EDGES, COLORS, peel, project


def local(i, edge):
    return {(z, e, x) for z, palette in zip((4+i, *edge), COLORS)
            for e in palette for x in EDGES[e-1]}


def full_class(edges):
    # All rows include the extra constant at the very end.
    rows = {(v,) + (0,)*(2*len(edges)+1) for v in range(4)}
    for i, edge in enumerate(edges):
        for z, e, x in local(i, edge):
            rows.add((z,) + (0, 0)*i + (e, x) +
                     (0, 0)*(len(edges)-i-1) + (0,))
    assert len(rows) == 196 and {len(x) for x in rows} == {18}
    assert max(max(x) for x in rows) == 11
    tested = 0
    for triple in combinations(range(18), 3):
        assert not peel(project(x, triple) for x in rows)
        tested += 1
    square = set(product(edges[0], (5, 6)))
    assert square <= {project(x, (0, 1)) for x in rows}
    assert peel(square) == square
    print(len(rows), "marginal functions on 18 inputs,", tested, "triple projections empty")
    return len(square)


def direct_moves(edges):
    # Represent one active pair with its owner and the three spare
    # actors. All other occupied pairs and their owners stay fixed.
    tests = 0
    for i, edge in enumerate(edges):
        rows = set()
        for z, a, end in local(i, edge):
            for chosen in combinations(range(4), 3):
                entries = [(z, a, end)] + [(c, 0, 0) for c in chosen]
                for actors in permutations(entries):
                    colors, tags, slots = zip(*actors)
                    rows.add((tags, slots, *colors))
        assert len(rows) == 24*4*factorial(4)
        for j in range(6):
            lines = Counter(row[:j] + row[j+1:] for row in rows)
            assert min(lines.values()) >= 2
            tests += len(rows)
    print(tests, "local move checks covering the eleven-factor construction")
    return factorial(11)*comb(4, 3)*24**len(edges)


def palettes(edges):
    # In a hypothetical equality, an aligned pair must meet a
    # specified perfect-matching edge regardless of the choice of color.
    matching = ((0, 1), (2, 3))
    assert Counter(c for edge in edges for c in edge) == {x: 4 for x in range(4)}
    assert {e for e in edges if edges.count(e) == 2} == set(matching)
    checked = 0
    for choices in product(matching, repeat=3):
        for requests in product([None]+edges, repeat=3):
            always = all(any(e is not None and c in e
                             for e, c in zip(requests, assignment))
                         for assignment in product(*choices))
            guaranteed = any(e == pair for e, pair in zip(requests, choices))
            assert always == guaranteed
            checked += 1
    print(checked, "three-spare alignment tests")


def earlier_gains():
    r = 12
    gains = set()
    for t in range(2, r+1):
        block = 2*t+3
        s = r % block
        gains.update([r//t, r-(r+t-1)//t, r-2*(r//(t+1))-min(2, r%(t+1)),
                      r-4*(r//block)-2*(s//(t+1))-min(2, s%(t+1))])
    assert set(range(1, r)) - gains == {5}
    print("Gains at 12 using earlier examples and the new witness", sorted(gains | {5}))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    edges = list(combinations(range(4), 2)) + [(0, 1), (2, 3)]
    copies = full_class(edges)
    rows = direct_moves(edges)
    print("Rows on 27 positions:", rows)
    print("Rows on 29 positions:", rows*copies)
    palettes(edges)
    earlier_gains()
    print("All checks passed.")

