"""Two independent translations in a DS table. See independent_shifts.pdf.

Run without arguments for the sharp example. Only Python 3.10+ and the local
construct.py and cycle_products.py are needed. For a table on two blocks
over Z/m and Z/n, use FILE --split k --moduli m n. The JSON file contains
a list of rows, with k inputs on the left. Supply the entire table.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
import json

import construct
import cycle_products


def forest(edges):
    """The leaves deleted and the surviving core, using degree peeling."""
    edges = set(edges)
    left, right = defaultdict(set), defaultdict(set)
    for x, y in edges:
        left[x].add(y)
        right[y].add(x)
    queue = [(v, a) for v, side in enumerate((left, right))
             for a, targets in side.items() if len(targets) == 1]
    removed = []
    for side, key in queue:
        p, q = (right, left) if side else (left, right)
        if not p[key]:
            continue
        target = p[key].pop()
        q[target].remove(key)
        removed.append((target, key) if side else (key, target))
        if len(q[target]) == 1:
            queue.append((1 - side, target))
    return removed, edges - set(removed)


def normalize(w, m):
    return tuple((v - w[0]) % m for v in w[1:])


def table_quotient(rows, k, m, n):
    if not rows or min(m, n) < 2:
        raise ValueError("Nonempty table and both moduli at least two required")
    d = len(next(iter(rows)))
    if not 2 <= k <= d - 2 or any(len(w) != d for w in rows):
        raise ValueError("Both blocks must have length at least two")
    for w in rows:
        if any(type(u) is not int or not 0 <= u < (m if i < k else n)
               for i, u in enumerate(w)):
            raise ValueError("Labels must be residues in the given ranges")
    r = {(normalize(w[:k], m), normalize(w[k:], n)) for w in rows}
    if len(r) * m * n != len(rows):
        raise ValueError("The table is not invariant under both translations")
    return d, r


def density(rows):
    return sum(len(rows) - len({w[:i] + w[i + 1:] for w in rows})
               for i in range(len(next(iter(rows)))))


def diagnose(rows, k, m, n, exhaustive=True):
    rows = set(map(tuple, rows))
    d, r = table_quotient(rows, k, m, n)
    block_ranks = (construct.dimension({w[:k] for w in rows}),
                   construct.dimension({w[k:] for w in rows}))
    print(f"{len(rows)} rows, {len(r)} normalized pairs, "
          f"block dimensions {block_ranks}")
    failures = []
    for i, j in combinations(range(k), 2):
        for a, b in combinations(range(d-k), 2):
            graph = {(((0,) + x)[j] - ((0,) + x)[i],
                      ((0,) + y)[b] - ((0,) + y)[a]) for x, y in r}
            graph = {(u % m, v % n) for u, v in graph}
            _, core = forest(graph)
            if core:
                failures.append((i, j, a+k, b+k))
    predicted = max(block_ranks) <= 2 and not failures
    print(f"Crossing projections with cyclic difference graphs {len(failures)}")
    if exhaustive:
        actual = {t for t, _ in construct.projections(rows, 4)}
        cross = {t for t in actual if t[1] < k <= t[2]}
        assert set(failures) == cross
        assert predicted == (not actual)
        print(f"Shattered four-input projections {len(actual)}")
    if not predicted:
        print("Dimension at least four")
        return False
    _, core = forest(r)
    assert not core
    vertices = len({x for x, y in r}) + len({y for x, y in r})
    components = vertices - len(r)
    e = density(rows)
    counts = construct.active_counts(list(rows))
    total = sum(v * c for v, c in counts.items())
    assert total <= 2 * e <= 4 * m * n * (len(r) - components)
    assert min(counts) <= 3
    print(f"Normalized forest with {vertices} vertices, {components} components")
    print(f"Total moves {total}, twice the line sum {2*e}, "
          f"upper bound {4*m*n*(len(r)-components)}")
    print("Move counts", dict(sorted(counts.items())))
    return True


def example(m=10):
    if m < 10 or gcd(3, m) != 1:
        raise ValueError("The example needs m >= 10 coprime to three")
    scale = pow(3, -1, m)
    x = {(a, b, scale*c % m, scale*d % m) for a, b, c, d in cycle_products.rows(m)}
    orbit = {(u, u, (u+2*scale) % m, (u+2*scale) % m) for u in range(m)}
    assert orbit <= x and len(x) == 4*m*(m-4)
    h = {a+b for a, b in product(x, orbit)} | {a+b for a, b in product(orbit, x)}
    assert len(h) == 2*m*len(x) - m*m
    counts = construct.active_counts(list(h))
    assert min(counts) == 3
    if m == 10:
        assert counts == {3: 3000, 4: 1600, 6: 100}
    assert next(construct.projections(h, 3), None)
    for j in range(8):
        assert len({w[:j] + w[j+1:] for w in h}) < len(h)
    return h


def maxima(weights):
    """Sum the largest edge weights in separate positive components."""
    adj = defaultdict(list)
    for (x, y), w in weights.items():
        adj[0, x].append(((1, y), w))
        adj[1, y].append(((0, x), w))
    todo = set(adj)
    ans = 0
    while todo:
        comp = [todo.pop()]
        best = 0
        for v in comp:
            for t, w in adj[v]:
                best = max(best, w)
                if t in todo:
                    comp.append(t)
                    todo.remove(t)
        ans += best
    return ans


def subtable_test(h, seed=9752):
    """Check the weighted inequality on randomly thinned tables."""
    from random import Random
    rng = Random(seed)
    classes = defaultdict(list)
    for w in sorted(h):
        classes[normalize(w[:4], 10), normalize(w[4:], 10)].append(w)
    for _ in range(50):
        weights = {}
        subset = set()
        for edge, rows in classes.items():
            n = rng.randrange(141) - 40
            if n > 0:
                weights[edge] = n
                subset.update(rng.sample(rows, n))
        assert density(subset) <= 2*(len(subset) - maxima(weights))
    print("Checked the weighted bound on 50 subtables")



def self_test():
    h0 = example()
    assert diagnose(h0, 4, 10, 10)
    subtable_test(h0)
    # A cycle on the normalized pairs gives a four-input pseudocube.
    r = {(a, b) for a in range(3) for b in (a, (a+1) % 3)}
    h = {(s, (s+x) % 3, t, (t+y) % 3)
         for x, y in r for s, t in product(range(3), repeat=2)}
    assert construct.peel(h) == h
    assert not diagnose(h, 2, 3, 3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate checks are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?")
    parser.add_argument("--split", type=int)
    parser.add_argument("--moduli", type=int, nargs=2)
    parser.add_argument("--size", type=int, default=10)
    args = parser.parse_args()
    if args.file is not None:
        if not args.split or not args.moduli:
            parser.error("Use --split and --moduli with a file")
        with open(args.file, encoding="utf-8") as f:
            data = json.load(f)
        diagnose(data, args.split, *args.moduli)
    elif args.size == 10:
        self_test()
    else:
        assert diagnose(example(args.size), 4, args.size, args.size)

