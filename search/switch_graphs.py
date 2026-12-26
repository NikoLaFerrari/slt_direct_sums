"""Switch construction for DS products. See switch_graphs.pdf.

Run --test with Python 3.10+ and construct.py next to this file.
Input files are JSON lists of distinct rows [a,x,b,y,z]. The roots
are x=0 and y=0. Other labels can be integers or strings. Use --full
for an independent check of the expanded table and its paired core.
"""

from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import argparse
import json
import random

import construct


def one_switch():
    result = set()
    for a in range(3):
        p = {0, 1, 2} - {a}
        q = {0, 1}
        for x, zs in enumerate((p ^ q, p, q)):
            result.update((a, x, z) for z in zs)
    return result


def two_switches():
    indices = ((0, 2, 3), (1, 2, 3))
    swap = (0, 2, 1, 3)
    return {(a, x, b, y) for a, x, b, y in product(
        range(2), range(3), range(2), range(3))
        if swap[indices[a][x]] != indices[b][y]}


def put(a, x, i):
    return ((i, a), 0 if i else x, x if i else 0)


def expand(rows, switches):
    for w in rows:
        for choices in product(range(2), repeat=switches):
            prefix = tuple(v for k, i in enumerate(choices)
                           for v in put(w[2 * k], w[2 * k + 1], i))
            yield prefix + w[2 * switches:]


def compatible(rows, switches, private):
    layer = list(expand(rows, switches))
    left = [w + (0,) for w in layer] if private else layer
    right = [w[:-1] + (0, w[-1]) for w in layer] if private else layer
    paired = construct.Product(left, right).solve()
    return paired


def required(rows, switches):
    counts = [Counter(w[:i] + w[i + 1:] for w in rows)
              for i in range(len(next(iter(rows))))]
    for w in rows:
        for i, count in enumerate(counts):
            if i < 2 * switches and i % 2 == 0 and w[i + 1] == 0:
                continue
            if count[w[:i] + w[i + 1:]] < 2:
                return False
    return True


def uncolored(rows):
    return {w[:4] for w in rows}


def parts(rows):
    """The graph and color tables seen at each nonroot vertex."""
    slices = defaultdict(set)
    for a, x, b, y, z in rows:
        slices[0, a].add((b, y, z))
        if x != 0:
            slices[1, x].add((b, y, z))
        slices[2, b].add((a, x, z))
        if y != 0:
            slices[3, y].add((a, x, z))
    return slices


def no_four(rows):
    return not construct.peel(uncolored(rows)) and not any(
        construct.peel(t) for t in parts(rows).values())


def cycle_rank(edges):
    """Dimension of the binary cycle space, ignoring isolated vertices."""
    parent = {}

    def find(p):
        parent.setdefault(p, p)
        while parent[p] != p:
            p = parent[p]
        return p

    rank = 0
    for a, x in edges:
        p = find((0, a))
        q = find((1, x))
        if p == q:
            rank += 1
        else:
            parent[p] = q
    return rank


def palette_stats(rows):
    graph = {(a, x) for a, x, z in rows}
    layers = defaultdict(set)
    for a, x, z in rows:
        layers[z].add((a, x))
    return len(layers), sum(map(cycle_rank, layers.values())), cycle_rank(graph)


def line_check(rows):
    """Check all lines without using the product algorithm."""
    rows = set(rows)
    assert rows
    for i in range(len(next(iter(rows)))):
        assert min(Counter(w[:i] + w[i + 1:] for w in rows).values()) >= 2


def test():
    one = one_switch()
    two = two_switches()
    assert len(one) == 16 and len(two) == 27
    assert palette_stats(one) == (3, 3, 3)
    for seed, n, private, size, dim in [
            (one, 1, True, 512, 2), (two, 2, False, 2916, 3)]:
        assert required(seed, n) and not construct.peel(seed)
        h = list(expand(seed, n))
        assert construct.dimension(h) == dim
        paired = compatible(seed, n, private)
        assert len(paired) == size
        for a, b in paired.pairs():
            assert all(a[3 * k][0] != b[3 * k][0] for k in range(n))
        line_check(tuple(zip(a, b)) for a, b in paired.pairs())
        paired.report()

    for k in [0, 2]:
        for e in {w[k:k + 2] for w in two}:
            m = 2 - k
            assert cycle_rank({w[m:m + 2] for w in two
                               if w[k:k + 2] == e}) == 1

    # Compare the projection test to directly peeling every four-set,
    # including on seeds failing the move conditions.
    rng = random.Random(479910)
    grid = list(product(range(2), repeat=5))
    for _ in range(500):
        p = rng.random()
        seed = {w for w in grid if rng.random() < p}
        if seed:
            h = list(expand(seed, 2))
            assert no_four(seed) == (next(construct.projections(h, 4), None)
                                     is None)
    print("All checks passed.")


def report(rows, full):
    if not rows or any(len(w) != 5 for w in rows):
        raise ValueError("Expected a nonempty table of [a,x,b,y,z] rows")
    passed = required(rows, 2)
    tags = len(construct.peel(uncolored(rows)))
    failed = [v for v, t in parts(rows).items() if construct.peel(t)]
    print("Lift conditions", passed)
    print("Uncolored core size", tags)
    print("Nonroot vertices with a core", failed)
    print("Gives eight under the criterion", passed and not tags and not failed)
    if full:
        h = list(expand(rows, 2))
        d = construct.dimension(h)
        print("Expanded dimension", d)
        assert (d <= 3) == (not tags and not failed)
        paired = compatible(rows, 2, True)
        if passed:
            assert len(paired) == 4 * len(rows) ** 2
        paired.report()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("json", type=Path, nargs="?")
    cli.add_argument("--test", action="store_true")
    cli.add_argument("--full", action="store_true")
    args = cli.parse_args()
    if args.test:
        test()
    if args.json:
        report({tuple(row) for row in json.loads(args.json.read_text())},
               args.full)
    elif not args.test:
        cli.error("Pass --test or an input JSON file")

