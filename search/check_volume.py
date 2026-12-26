"""Verify the 7/2 volume bound by enumerating three-coordinate projections.

Use one representative per pair graph.  With --all-layers keep all its
layer multisets, including those equivalent by a graph automorphism.
No SAT solver or external Python module is used.  Run with assertions on.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product

from search_ds import core

LIMIT = 28  # strict upper bound in units of 2**(d-3)
PAIRS = ((0, 1), (0, 2), (1, 2))


def indices(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


def components(points):
    """Equate cells on two-point lines. Return classes and all longer lines."""
    lines = defaultdict(list)
    for w in points:
        for i in range(len(w)):
            lines[i, w[:i] + w[i+1:]].append(w)
    linked = {w: set() for w in points}
    for words in lines.values():
        assert len(words) >= 2
        if len(words) == 2:
            a, b = words
            linked[a].add(b)
            linked[b].add(a)
    out = []
    remaining = set(points)
    while remaining:
        component = {remaining.pop()}
        todo = list(component)
        while todo:
            fresh = linked[todo.pop()] & remaining
            todo.extend(fresh)
            component.update(fresh)
            remaining.difference_update(fresh)
        out.append(tuple(sorted(component)))
    classes = tuple(sorted(out, key=lambda x: (len(x), x)))
    other = [v for v in lines.values() if len(v) > 2]
    return classes, other


@lru_cache(maxsize=50000)
def chains(pair):
    c, _ = components(pair)
    if any(core(x) for x in c):
        return None
    return tuple((tuple(sorted({a for a, _ in x})), tuple(sorted({b for _, b in x})))
                 for x in c if len(x) > 1)


def graphs(m, n):
    """All full leafless graphs with at most 13 edges, up to row and column permutations."""
    masks = sorted((i for i in range(1 << n) if i.bit_count() >= 2),
                   key=lambda i: (i.bit_count(), i))

    def rows(prefix, low, cost):
        if len(prefix) == m:
            if all(sum((r >> j) & 1 for r in prefix) >= 2 for j in range(n)):
                yield prefix
            return
        for t in range(low, len(masks)):
            price = masks[t].bit_count()
            if cost + (m - len(prefix)) * price > 13:
                break
            yield from rows(prefix + (masks[t],), t, cost + price)

    reorder = [[sum(1 << p[j] for j in indices(r)) for r in range(1 << n)]
               for p in permutations(range(n))]
    seen = set()
    for seq in rows((), 0, 0):
        if seq in seen:
            continue
        autos = []
        for perm in reorder:
            new = [perm[r] for r in seq]
            key = tuple(sorted(new, key=lambda i: (i.bit_count(), i)))
            seen.add(key)
            if key == seq:
                for p in permutations(range(m)):
                    if all(seq[p[i]] == new[i] for i in range(m)):
                        autos.append((p, perm))
        pairs = tuple((i, j) for i, r in enumerate(seq) for j in indices(r))
        if chains(pairs) is not None:
            yield pairs, autos


def projections(m, n, k, all_layers):
    for pairs, autos in graphs(m, n):
        # A layer is a subgraph in which every vertex has degree 0 or >= 2.
        incidence = [sum(1 << i for i, x in enumerate(pairs) if x[j] == v)
                     for j, q in enumerate((m, n)) for v in range(q)]
        last = LIMIT - 1 - 4 * (k - 1)
        full = (1 << len(pairs)) - 1
        layers = [s for s in range(1, full + 1) if 4 <= s.bit_count() <= last
                  and all((s & h).bit_count() != 1 for h in incidence)]
        layers.sort(key=lambda i: (i.bit_count(), i))
        orders = []
        if not all_layers:
            for p, perm in autos:
                # The action permutes edge indices and hence the list of layers.
                mapping = [pairs.index((p[i], perm[1 << j].bit_length() - 1)) for i, j in pairs]
                orders.append([layers.index(sum(1 << mapping[j] for j in indices(x)))
                               for x in layers])

        def pick(prefix, cost, absent, once):
            left = k - len(prefix)
            if cost + 2 * absent.bit_count() + once.bit_count() >= LIMIT:
                return
            if left == 0:
                if absent or once:
                    return
                if any(tuple(sorted(f[i] for i in prefix)) < prefix for f in orders):
                    return
                yield tuple((*pairs[i], a) for a, t in enumerate(prefix) for i in indices(layers[t]))
                return
            if left == 1 and absent:
                return
            for i in range(prefix[-1] if prefix else 0, len(layers)):
                h = layers[i]
                if cost + h.bit_count() * left >= LIMIT:
                    break
                if left == 1 and (once & ~h):
                    continue
                yield from pick(prefix + (i,), cost + h.bit_count(),
                                absent & ~h, (once & ~h) | (absent & h))

        yield from pick((), 0, full, 0)


def partitions(n, prefix=()):
    if len(prefix) == n:
        if len(set(prefix)) < n:
            yield prefix
        return
    for v in range(max(prefix, default=-1) + 2):
        yield from partitions(n, prefix + (v,))


def alternatives(table, p, s):
    """For each excluded label of factor s and each of the other factor,
    list the alternative joint labels that avoid both exclusions."""
    a, b = table[s], table[1-s]
    return [[[i for i in range(len(a)) if i != p and a[i] != x and b[i] != y]
             for y in set(b) - {b[p]}] for x in set(a) - {a[p]}]


def charge(table, p):
    if any(len(set(t)) == 2 and t.count(t[p]) == 1 for t in table):
        return 14
    if any(not opts for row in alternatives(table, p, 0) for opts in row):
        return 8
    return 4


@lru_cache(None)
def tables(q):
    candidates = []
    for a, b in product(partitions(q), repeat=2):
        if len(set(zip(a, b))) == q:
            cost = tuple(charge((a, b), p) for p in range(q))
            if sum(cost) < LIMIT:
                candidates.append(((a, b), cost))
    return candidates


def constant(t, x):
    return all(t[z] == t[x[0]] for z in x[1:])


@lru_cache(maxsize=20000)
def domain(sizes, must):
    return tuple(tab for tab, costs in tables(len(sizes))
                 if sum(map(max, sizes, costs)) < LIMIT
                 and all(any(constant(t, x) for t in tab) for x in must))


def transfer(labs, levels, slack):
    for i, parts in enumerate(levels):
        for p, part in enumerate(parts):
            if len(part) + slack >= 8:
                continue
            for s in (0, 1):
                contexts = {v: {tuple(labs[j][s][x[j]] for j in range(3) if j != i)
                                for x in part if x[:i] + (v,) + x[i+1:] in other}
                            for v, other in enumerate(parts)}
                for row in alternatives(labs[i], p, s):
                    # The same first marginal row must work against every
                    # excluded label in the second marginal, and conversely.
                    if not set.intersection(*(set().union(*(contexts[v] for v in opts))
                                              for opts in row)):
                        return False
    return True


@lru_cache(maxsize=200000)
def acyclic(pairs, a, b):
    return not core({(a[x], b[y]) for x, y in pairs})


def possible(T, shape, classes, paths):
    slack = LIMIT - 1 - len(T)
    levels = [[{x for x in T if x[i] == v} for v in range(q)] for i, q in enumerate(shape)]
    must = [set() for _ in shape]
    for (i, j), path in paths.items():
        for u, v in path:
            must[i].add(u)
            must[j].add(v)
    # If a whole level costs less than six, its slice is a binary box.
    for i, parts in enumerate(levels):
        for part in parts:
            if len(part) + slack < 6:
                for j in range(3):
                    if j != i:
                        must[j].add(tuple(sorted({x[j] for x in part})))
    can = []
    for q, parts, req in zip(shape, levels, must):
        can.append(domain(tuple(map(len, parts)), tuple(sorted(u for u in req if len(u) > 1))))
        if not can[-1]:
            return False

    # A class costing >=7/2 per cell can pay for a residual gap.
    small = [c for c in classes if 2 * (LIMIT - len(T)) <= 5 * len(c)]
    both = []
    later = []
    for c in small:
        cols = [tuple(sorted({x[i] for x in c})) for i in range(3)]
        if any(all(any(constant(t[s], cols[i]) for t in can[i]) for i in range(3))
               for s in (0, 1)):
            later.append((c, cols))
        else:
            both.append(c)
    graphs = {(i, j): [tuple(sorted({(w[i], w[j]) for w in c})) for c in both]
              for i, j in PAIRS}

    def pair_ok(i, a, j, b):
        if not all(any(constant(a[s], u) and constant(b[s], v) for s in (0, 1))
                   for u, v in paths[i, j]):
            return False
        return all(acyclic(p, a[s], b[s]) for p in graphs[i, j] for s in (0, 1))

    def remaining(labs):
        for c, cols in later:
            if any(all(constant(labs[i][s], cols[i]) for i in range(3)) for s in (0, 1)):
                continue
            for i, j in PAIRS:
                p = tuple(sorted({(w[i], w[j]) for w in c}))
                if any(not acyclic(p, labs[i][s], labs[j][s]) for s in (0, 1)):
                    return False
        return transfer(labs, levels, slack)

    for x in can[0]:
        ys = [y for y in can[1] if pair_ok(0, x, 1, y)]
        if ys:
            zs = [z for z in can[2] if pair_ok(0, x, 2, z)]
            for y, z in product(ys, zs):
                if pair_ok(1, y, 2, z) and remaining((x, y, z)):
                    return True
    return False


def classify(classes, longer):
    owner = {w: i for i, c in enumerate(classes) for w in c}
    lines = {tuple(sorted(owner[x] for x in words)) for words in longer}
    sizes = tuple(map(len, classes))
    if sizes in ((7, 7, 13), (1, 13, 13)):
        assert lines == {(0, 1, 2)}
        return 'one equation'
    assert sizes == (4, 4, 4, 4, 8)
    assert len(lines) == 2 and all(len(line) == 3 for line in lines)
    assert sorted(x for line in lines for x in line) == [0, 1, 2, 3, 4, 4]
    return 'two equations'


def check(shape, all_layers):
    stats = Counter()
    for T in projections(*shape, all_layers):
        paths = {(i, j): chains(tuple(sorted({(x[i], x[j]) for x in T}))) for i, j in PAIRS}
        if any(c is None for c in paths.values()):
            continue
        groups, longer = components(T)
        if any(core(c) for c in groups):
            continue
        stats['projections'] += 1
        if possible(T, shape, groups, paths):
            stats[classify(groups, longer)] += 1
    print(shape, dict(stats), flush=True)
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all-layers', action='store_true')
    parser.add_argument('--shape', help='check a single ordered triple, e.g. 445')
    args = parser.parse_args()
    for shape in combinations_with_replacement((4, 5, 6), 3):
        if args.shape is None or shape == tuple(map(int, args.shape)):
            check(shape, args.all_layers)
