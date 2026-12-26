"""Compute the coarsest partition with uniform, equal-or-disjoint projections.

Run with --test for examples or give a JSON array of rows. A JSON object with
'rows' and an optional 'blocks' vector starts refinement at a chosen partition.
The routine uses all subsets of the inputs, so its cost is exponential in the
number of inputs. Use only a few inputs. Python 3.10+ and construct.py suffice.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
import json
from pathlib import Path

from construct import active_counts, dimension, freeze, wang


def project(row, keep):
    return tuple(row[i] for i in keep)


def subsets(n):
    for k in range(n + 1):
        yield from combinations(range(n), k)


def intern(keys):
    ids = {}
    return [ids.setdefault(k, len(ids)) for k in keys]


def refine(rows, start=None):
    """Refine block IDs by the list of block counts over each projection."""
    n = len(rows[0])
    ids = [0] * len(rows) if start is None else intern(start)
    if len(ids) != len(rows):
        raise ValueError("Provide one block ID per row")
    while True:
        new = ids
        for keep in subsets(n):
            if not keep or len(keep) == n:
                continue
            keys = [project(x, keep) for x in rows]
            counts = defaultdict(Counter)
            for p, b in zip(keys, ids):
                counts[p][b] += 1
            signatures = intern(tuple(sorted(c.items())) for c in counts.values())
            by_key = dict(zip(counts, signatures))
            new = intern(zip(new, (by_key[p] for p in keys)))
        if new == ids:
            return ids
        ids = new


def groups(rows, ids):
    blocks = defaultdict(list)
    for x, b in zip(rows, ids):
        blocks[b].append(x)
    return list(blocks.values())


def verify(blocks):
    """Independently verify both projection conditions."""
    for keep in subsets(len(blocks[0][0])):
        owner = {}
        for block in blocks:
            c = Counter(project(x, keep) for x in block)
            if len(set(c.values())) != 1:
                return False
            support = frozenset(c)
            for v in c:
                if owner.setdefault(v, support) != support:
                    return False
    return True


def parity(order):
    """Sign of a permutation of range(len(order))."""
    seen = set()
    sign = 1
    for i in order:
        if i not in seen:
            sign *= -1
            while i not in seen:
                seen.add(i)
                i = order[i]
                sign *= -1
    return sign


def signed_columns(blocks, a):
    """Yield the signed projection columns. The block rows use input order."""
    m = max(map(len, blocks))
    largest = [b for b in blocks if len(b) == m]
    for keep in combinations(range(len(blocks[0][0])), a):
        columns = defaultdict(dict)
        orderings = {}
        for i, block in enumerate(largest):
            values = [project(x, keep) for x in block]
            support = frozenset(values)
            if len(support) == m:
                if support not in orderings:
                    orderings[support] = {v: j for j, v in enumerate(values)}
                order = orderings[support]
                columns[support][i] = parity([order[v] for v in values])
        for support, column in columns.items():
            yield keep, support, column


def rank2(columns):
    pivots = {}
    for c in columns:
        x = sum(1 << i for i in c)
        while x:
            t = x.bit_length() - 1
            if t not in pivots:
                pivots[t] = x
                break
            x ^= pivots[t]
    return len(pivots)


def report(rows, start=None, a=3, check=False):
    if not rows or len(set(rows)) != len(rows) or len(set(map(len, rows))) != 1:
        raise ValueError("Give a nonempty table of distinct, equally long rows")
    blocks = groups(rows, refine(rows, start))
    if check and not verify(blocks):
        raise RuntimeError("The projection conditions failed")
    sizes = Counter(map(len, blocks))
    m = max(sizes)
    big = [b for b in blocks if len(b) == m]
    moves = Counter()
    for b in big:
        c = active_counts(b)
        if len(c) != 1:
            raise RuntimeError("Unequal numbers of internal moves")
        moves[next(iter(c))] += 1
    print(f"{len(rows)} rows, {len(blocks)} blocks, largest size {m}, "
          f"{sizes[m]} largest blocks")
    print(f"Moves per row {dict(active_counts(rows))}, "
          f"internal moves in the largest blocks {dict(moves)}")
    if min(moves) == 0:
        print("Some largest block has no internal move.")
    else:
        cols = [c for _, _, c in signed_columns(blocks, a)]
        print(f"Projection matrix {len(big)} by {len(cols)}, "
              f"rank over F_2 is {rank2(cols)}")
        print("The matrix test assumes the stated dimension and move bounds.")
    return blocks


def test():
    from cycle_products import rows
    for title, h in (("Wang", list(wang())), ("Two cycles", list(rows(10)))):
        print(title)
        blocks = report(h, a=2, check=True)
        assert dimension(h) == 2 and min(active_counts(h)) >= 3
        assert any(not max(active_counts(b)) for b in blocks
                   if len(b) == max(map(len, blocks)))

    # No move between rows in the Latin square changes just one input.
    print("Cyclic Latin square")
    h = [(x, y, (x + y) % 5) for x, y in product(range(5), repeat=2)]
    blocks = report(h, a=2, check=True)
    assert len(blocks) == 1
    assert len(list(signed_columns(blocks, 2))) == 3

    # Six independent bits give a single block with six internal moves.
    # This fails the target rank bound. There are no injective triples.
    print("Six binary inputs")
    h = list(product(range(2), repeat=6))
    blocks = report(h, check=True)
    assert len(blocks) == 1 and not list(signed_columns(blocks, 3))

    # The second block lists the shared first labels in reverse order.
    h = [(0, "x"), (1, "x"), (1, "y"), (0, "y")]
    blocks = groups(h, refine(h, [0, 0, 1, 1]))
    assert verify(blocks)
    assert [c for _, _, c in signed_columns(blocks, 1)] == [{0: 1, 1: -1}]

    # One uneven projection forces a refinement even with one initial block.
    h = [(0, 0), (0, 1), (1, 0)]
    assert not verify([h])
    assert len(groups(h, refine(h))) == 3
    print("All checks passed.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--test", action="store_true")
    p.add_argument("--check", action="store_true", help="recheck all projections")
    p.add_argument("--dimension", type=int, default=3, help="size of keys to test")
    p.add_argument("input", nargs="?", type=Path)
    args = p.parse_args()
    if args.test:
        test()
    if args.input:
        data = json.loads(args.input.read_text())
        if isinstance(data, list):
            data = {"rows": data}
        initial = data.get("blocks")
        report(list(freeze(data["rows"])), None if initial is None else freeze(initial),
               args.dimension, args.check)
    elif not args.test:
        p.print_usage()
