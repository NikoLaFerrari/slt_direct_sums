"""Parity test from six_input_cycles.pdf, on rows ordered (p,a,b,q,c,d).

Python 3.10+ and the local construct.py suffice. Run --test for examples
and small grid counts, or give a JSON file containing an array of rows.
When given --output FILE, save one set of rows canceling all triples.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import argparse
import json

import construct


def vector(indices):
    bits = 0
    for i in indices:
        bits ^= 1 << i
    return bits


def kernel(columns):
    """Return nullity and one nonzero kernel vector, if present."""
    pivots = {}
    witness = nullity = 0
    for j, bits in enumerate(columns):
        which = 1 << j
        while bits:
            i = bits.bit_length() - 1
            if i not in pivots:
                pivots[i] = bits, which
                break
            col, relation = pivots[i]
            bits ^= col
            which ^= relation
        if not bits:
            nullity += 1
            witness = witness or which
    return nullity, witness


def partners(rows):
    pairs = defaultdict(set)
    for t, i, j in rows:
        pairs[i, j].add(t)
    if not all(len(pair) == 2 for pair in pairs.values()):
        raise ValueError("Each shared pair must have exactly two private labels")
    return pairs


def check_parity(rows):
    """An independent check on all triples of the original labels."""
    if not rows or len(set(rows)) != len(rows):
        return False
    for t in combinations(range(6), 3):
        counts = Counter(tuple(row[i] for i in t) for row in rows)
        if any(c % 2 for c in counts.values()):
            return False
    return True


def split(pairs):
    """One copy of a private label per component of its bipartite graph."""
    sites = defaultdict(set)
    for x, u in pairs.items():
        for label in u:
            sites[label].add(x)
    copies = defaultdict(list)
    for label, todo in sites.items():
        buckets = defaultdict(list)
        for x in todo:
            for j in range(2):
                buckets[j, x[j]].append(x)
        while todo:
            first = todo.pop()
            stack = [first]
            while stack:
                x = stack.pop()
                copies[x].append((label, first))
                for j in range(2):
                    for z in buckets.pop((j, x[j]), []):
                        if z in todo:
                            todo.remove(z)
                            stack.append(z)
    return copies


def inspect(rows):
    h = set(rows)
    if not h or any(len(z) != 6 for z in h):
        raise ValueError("Expected a nonempty table of six-input rows")
    xs = partners(z[:3] for z in h)
    ys = partners(z[3:] for z in h)
    a, b = split(xs), split(ys)
    faces = list(dict.fromkeys((z[1:3], z[4:]) for z in sorted(h)))
    if 4 * len(faces) != len(h):
        raise ValueError("All four private combinations must occur at each site")
    edges = {}
    links = defaultdict(list)
    columns = []
    for x, y in faces:
        for u, v in product(a[x], b[y]):
            links[u, v].append((x, y))
        sides = [(0, x, v) for v in b[y]] + [(1, u, y) for u in a[x]]
        columns.append(vector(edges.setdefault(side, len(edges)) for side in sides))

    def curvature(link):
        r, s = map(lambda z: len(set(z)), zip(*link))
        return len(link) - 2 * r - 2 * s + 4

    chi = len(faces) - len(edges) + len(links)
    values = Counter(map(curvature, links.values()))
    assert sum(k * n for k, n in values.items()) == 4 * chi
    nullity, relation = kernel(columns)
    selected = []
    for k in construct.indices(relation):
        x, y = faces[k]
        selected.extend((p, *x, q, *y) for p, q in product(xs[x], ys[y]))
    if relation:
        assert set(selected).issubset(h) and check_parity(selected)
    moves = min(construct.active_counts(list(h)))
    if moves >= 5:
        assert nullity >= chi + 1
    summary = dict(rows=len(h), minimum_moves=moves, squares=len(faces),
                   edges=len(edges), vertices=len(links), euler=chi,
                   link_defects=dict(values), nullity=nullity,
                   selected_rows=len(selected))
    return summary, selected


def grids(m, n):
    """Exhaustive enumeration using only the horizontal-neighbor condition."""
    full = (1 << n) - 1
    needs = {}
    for row in range(full + 1):
        left = (row << 1) & full | (row >> (n - 1))
        right = (row >> 1) | ((row & 1) << (n - 1))
        if not (row & ~(left | right)):
            needs[row] = row & ~(left & right)

    def valid(i, j, k):
        return not (j & ~(i | k) or needs[j] & ~(i & k))

    def extend(prefix):
        if len(prefix) == m:
            if valid(prefix[-2], prefix[-1], prefix[0]) and valid(
                    prefix[-1], prefix[0], prefix[1]):
                yield prefix
            return
        for row in needs:
            if len(prefix) < 2 or valid(prefix[-2], prefix[-1], row):
                yield from extend(prefix + [row])

    counts = Counter()
    for grid in extend([]):
        active = size = 0
        for row in grid:
            active |= row
            size += row.bit_count()
        if size:
            r = m - grid.count(0)
            s = active.bit_count()
            assert size >= 2 * r + 2 * s - 4
            counts[size == 2 * r + 2 * s - 4] += 1
    return sum(counts.values()), counts[True]


def example(n, holes):
    part = [((i + j + k) % n, i, j) for i, j, k in product(
        range(n), range(n), range(2))]
    return [x + y for x, y in product(part, repeat=2)
            if (x[1:], y[1:]) not in holes]


def test():
    for m, n in [(4, 4), (5, 4), (6, 4), (5, 5), (6, 5), (6, 6)]:
        total, sharp = grids(m, n)
        assert sharp
        print(f"{m} x {n} grids, {total} nonempty and {sharp} tight")
    for n in [2, 3, 4, 6]:
        h = example(n, {((0, 0), (0, 0))})
        summary, witness = inspect(h)
        assert summary["minimum_moves"] == 5
        assert min(summary["link_defects"]) >= 0
        assert construct.dimension(witness) >= 4
        print(summary)

    # Disconnected label graphs at p and q. Both copies use the same
    # private alphabets and disjoint ordinary labels.
    h = example(3, {((0, 0), (0, 0))})
    h += [(p, a + 3, b + 3, q, c + 3, d + 3) for p, a, b, q, c, d in h]
    summary, witness = inspect(h)
    assert summary["vertices"] == 18 and check_parity(witness)
    print(summary)
    print("All checks passed.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("json", type=Path, nargs="?")
    cli.add_argument("--test", action="store_true")
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    if args.test:
        test()
    if args.json:
        summary, witness = inspect([construct.freeze(z)
                                    for z in json.loads(args.json.read_text())])
        print(summary)
        if witness and args.output:
            args.output.write_text(json.dumps(witness) + "\n")
    elif not args.test:
        cli.error("Pass --test or an input JSON file")

