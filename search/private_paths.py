"""Examples and exact checks for private_paths.pdf. Run without -O."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from random import Random

import construct

U = """000 001 010 012 021 022 100 102 111 112
       120 121 200 202 210 211 220 221 222"""
V = """010 013 020 023 101 103 111 112
       122 123 202 203 211 213 221 222
       302 303 310 311 312 313 320 321"""


def triples(source):
    return {tuple(map(int, word)) for word in source.split()}


def project(table, inputs):
    return {tuple(w[i] for i in inputs) for w in table}


def missing(table):
    defects = set()
    for i in range(len(next(iter(table)))):
        counts = Counter(w[:i] + w[i+1:] for w in table)
        defects.update((w, i) for w in table if counts[w[:i] + w[i+1:]] == 1)
    return defects


def cycle_rank(graph):
    """Count components of the bipartite graph on its used vertices."""
    adj = defaultdict(set)
    for i, j in graph:
        adj[0, i].add((1, j))
        adj[1, j].add((0, i))
    seen = set()
    components = 0
    for v in adj:
        if v in seen:
            continue
        components += 1
        todo = [v]
        seen.add(v)
        for u in todo:
            for w in adj[u] - seen:
                seen.add(w)
                todo.append(w)
    return len(graph) - len(adj) + components


def layer():
    def shift(a, s):
        return a+s if a else 0
    return ({(0, b, a+1, c) for a, b, c in triples(U)}
            | {(1, shift(a, 2), shift(b, 3), c) for a, b, c in triples(V)}
            | {(s, 0, 0, d) for s, d in product(range(2), repeat=2)})


def check_layer():
    assert missing(triples(U)) == {((0, 0, 1), 0)}
    assert missing(triples(V)) == {((1, 0, 1), 0)}
    h = layer()
    assert len(h) == 47 and construct.active_counts(list(h)) == {3: 47}
    assert [len(set(c)) for c in zip(*h)] == [2, 6, 6, 4]
    assert construct.dimension(h) == 2
    forests = [p for p in combinations(range(4), 2)
               if not cycle_rank(project(h, p))]
    assert forests == [(0, 1), (0, 2)]
    t = project(h, (1, 2, 3))
    history = [len(t)]
    while t:
        bad = missing(t)
        assert bad
        t -= {w for w, _ in bad}
        history.append(len(t))
    assert history == [45, 44, 43, 41, 37, 33, 27, 20, 11, 3, 0]
    print("47 rows, three moves each, dimension two. Deletion sizes", history)


def check_count():
    g = {(0, 0), (0, 1), (1, 1)}
    graphs = [set(product(range(2), set(range(3))-{t})) for t in range(3)]
    layers = [{a+b for a in g for b in k} for k in graphs]
    assert all(min(construct.active_counts(list(h))) == 3 for h in layers)
    assert set(Counter(w for h in layers for w in h).values()) == {2}
    left = sum(cycle_rank(g) + cycle_rank(k) for k in graphs)
    right = 2*(cycle_rank(g) + cycle_rank(set.union(*graphs)))
    assert (left, right) == (3, 4)
    assert construct.dimension({(i,)+w for i, h in enumerate(layers)
                                for w in h}) == 4
    print("Local cycle counts", left, right)


def relations(words, order):
    """Basis of arrays with zero moments through order, over the rationals.

    Eliminate columns of the tuple indicator matrix, carrying an identity
    matrix. Work with integers throughout, dividing out common factors.
    """
    axes = list(combinations(range(len(words[0])), order))
    pivots = {}
    basis = []
    for index, word in enumerate(words):
        row = {(a, tuple(word[i] for i in a)): 1 for a in axes}
        row[None, index] = 1
        while True:
            key = min((k for k in row if k[0] is not None), default=None)
            if key is None:
                basis.append({i: v for (_, i), v in row.items()})
                break
            if key not in pivots:
                pivots[key] = row
                break
            pivot = pivots[key]
            a, b = pivot[key], row[key]
            combined = {k: a*row.get(k, 0) - b*pivot.get(k, 0)
                        for k in row.keys() | pivot.keys()}
            common = gcd(*combined.values())
            row = {k: v//common for k, v in combined.items() if v}
    return basis


def cubical_example(r, copies):
    # Different cubes have disjoint alphabets at every input. Hence every
    # connected projected pseudocube is contained in one copy.
    d = 2*r+1
    parts = [set(), set()]
    for k in range(copies):
        for w in product(range(2), repeat=d):
            parts[int(sum(w) > r)].add(tuple(2*k+x for x in w))
    assert all(construct.dimension(h) == r for h in parts)
    rows = sorted(set.union(*parts))
    nullity_r = len(relations(rows, r))
    basis = relations(rows, 2*r)
    assert len(basis) == copies and 2*nullity_r == len(rows)
    assert {frozenset(v) for v in basis} == {
        frozenset(i for i, w in enumerate(rows) if w[0]//2 == k)
        for k in range(copies)}
    assert all(all(abs(c) == 1 for c in v.values()) for v in basis)
    print("Cover dimension", r, "rows", len(rows), "disjoint supports", len(basis))


def paths(lengths):
    """Internally disjoint paths. Endpoints are on the same side for even lengths."""
    assert all(n >= 2 and n % 2 == lengths[0] % 2 for n in lengths)
    for t, n in enumerate(lengths):
        v = [0] + [10*t+j+2 for j in range(1, n)] + [1]
        yield {(v[j], v[j+1]) if j % 2 == 0 else (v[j+1], v[j])
               for j in range(n)}


def check_paths():
    rng = Random(417)
    tests = 0
    for sizes in [(2, 2, 2), (3, 3, 5), (2, 4, 6), (3, 5, 5, 7)]:
        graph = list(paths(sizes))
        assert cycle_rank(set.union(*graph)) == len(sizes)-1
        for _ in range(24):
            cubes = [set() for _ in sizes]
            for w in product(range(2), repeat=3):
                for t in rng.sample(range(len(cubes)), rng.randint(2, len(cubes))):
                    cubes[t].add(w)
            small = {(t,)+w for t, h in enumerate(cubes) for w in h}
            large = {e+w for t, h in enumerate(cubes) for w in h for e in graph[t]}
            for axes in combinations(range(3), 2):
                s = construct.peel(project(small, (0,)+tuple(i+1 for i in axes)))
                l = construct.peel(project(large, (0, 1)+tuple(i+2 for i in axes)))
                assert l == {e+w[1:] for w in s for e in graph[w[0]]}
                tests += 1
    print("Compared path projections", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions by running without -O.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    check_layer()
    check_count()
    for order in (1, 2, 3):
        cubical_example(order, 1)
    if args.test:
        for order, number in [(1, 6), (2, 3), (3, 2)]:
            cubical_example(order, number)
        check_paths()

