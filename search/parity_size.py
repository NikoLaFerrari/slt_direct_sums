"""Exact minimum size of a pseudocube with no nonempty even subset.

Run with Python 3.10 or later. No dependencies or certificate files.
The search rules and dimension reduction are in parity_size.tex.
"""
import argparse
from collections import Counter, defaultdict
from itertools import permutations, product


def lines(rows):
    for j in range(len(rows[0])):
        groups = defaultdict(list)
        for i, w in enumerate(rows):
            groups[w[:j] + w[j+1:]].append(i)
        yield from groups.values()


def even_dimension(rows):
    """Nullity of the full line matrix over the two-element field."""
    pivots = {}
    for line in lines(rows):
        if len(line) < 2:
            raise ValueError("not a pseudocube")
        v = sum(1 << i for i in line)
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(rows) - len(pivots)


def blocks(rows):
    """All pairs on a two-point line have identical sets of completions."""
    part = list(range(len(rows)))
    for line in lines(rows):
        if len(line) == 2:
            a, b = (part[i] for i in line)
            if a != b:
                part = [a if x == b else x for x in part]
    groups = defaultdict(list)
    for i, label in enumerate(part):
        groups[label].append(rows[i])
    return tuple(groups.values())


def layers(parts):
    """All nonempty unions of blocks that are themselves pseudocubes."""
    for mask in range(1, 1 << len(parts)):
        layer = [w for i, part in enumerate(parts) if mask >> i & 1 for w in part]
        if all(len(line) >= 2 for line in lines(layer)):
            yield mask, layer


def extend(parts, choices, r, q):
    """Choose q layers in sorted order. Every block must occur twice or more."""
    full = (1 << len(parts)) - 1
    # In a prefix of length r+1 we require 16 |P| < 43 * 2^(r+1).
    limit = ((43 << (r+1)) - 1) // 16
    options = sorted(choices, key=lambda a: (len(a[1]), a[0]))

    def visit(path, start, free, once, twice):
        left = q - len(path)
        if left == 0:
            if twice == full:
                yield tuple(w + (j,) for j, layer in enumerate(path) for w in layer)
            return
        if left == 1 and once != full:
            return
        # Both masks include blocks with higher multiplicity.
        need = full ^ twice if left == 1 else full ^ once if left == 2 else 0
        for i in range(start, len(options)):
            mask, layer = options[i]
            if left * len(layer) > free:
                break
            if need & ~mask:
                continue
            yield from visit(path + (layer,), i, free-len(layer),
                             once | mask, twice | (once & mask))

    yield from visit((), 0, limit, 0, 0)


def pair_key(rows, q):
    """Canonical bipartite graph by permuting the last side and sorting the first."""
    adj = defaultdict(list)
    for x, y in rows:
        adj[x].append(y)
    return min(tuple(sorted(sum(1 << p[y] for y in a) for a in adj.values()))
               for p in permutations(range(q)))


def search(symmetry=True):
    counts = defaultdict(Counter)
    pairs = set()

    def visit(rows, q):
        r = len(rows[0])
        c = counts[r]
        c['generated'] += 1
        if any(len({(w[i], w[-1]) for w in rows}) < 8 for i in range(r-1)):
            return
        c['pairs'] += 1
        if symmetry and r == 2:
            key = pair_key(rows, q)
            if key in pairs:
                return
            pairs.add(key)
        c['tested'] += 1
        # This test MUST precede the rule for proper prefixes.
        if even_dimension(rows) == 0:
            raise AssertionError(("parity-free candidate", rows))
        parts = blocks(rows)
        choices = list(layers(parts))
        if any(mask.bit_count() == 1 for mask, layer in choices):
            return
        c['expanded'] += 1
        for width in range(3, q+1):
            for nxt in extend(parts, choices, r, width):
                visit(nxt, width)

    for width in range(3, 6):
        visit(tuple((a,) for a in range(width)), width)
    return counts


def example():
    # Four binary squares surround the empty cell along its two axes.
    # Each entry lists allowed (first,second) labels, indexed by (third,fourth).
    cells = (
        ("", "00 01 10 11", "00 01 10 11"),
        ("00 01 10 11", "00 01 02 11 12 20 21", "00 02 10 11 12 20 21"),
        ("00 01 10 11", "01 02 10 12 20 21", "00 01 02 11 12 20 21"),
    )
    return tuple((int(a), int(b), i, j) for i, j in product(range(3), repeat=2)
                 for a, b in cells[i][j].split())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true",
                        help="also visit different labelings of the first pair")
    args = parser.parse_args()
    sample = example()
    if len(set(sample)) != 43 or len(sample) != 43 or even_dimension(sample):
        raise AssertionError("43-row example failed")
    if len(blocks(sample)) != 1 or Counter(map(len, lines(sample))) != {2: 68, 3: 12}:
        raise AssertionError("43-row line structure disagrees")
    boundary = tuple((i, j, k) for k, mask in enumerate((238, 245, 350, 371))
                     for i in range(3) for j in range(3) if mask >> (3*i+j) & 1)
    if len(boundary) != 24 or even_dimension(boundary):
        raise AssertionError("24-row boundary example failed")
    print("43 distinct rows, all lines have at least two rows, parity nullity zero.")
    print(" r    generated    pairs    tested    expanded")
    stats = search(not args.all_pairs)
    for r, counter in sorted(stats.items()):
        print(f"{r:2}  {counter['generated']:11} {counter['pairs']:8}"
              f" {counter['tested']:9} {counter['expanded']:11}")
    print("Exhausted. No smaller ratio is possible.")


if __name__ == "__main__":
    main()
