"""Exact graph certificates for private_cycles.pdf. Run without -O."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

import construct
from line_sums import dependencies, indicators, rank


K4 = tuple(combinations(range(4), 2))
PAIRS = ((0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (1, 3))


def subsets(n):
    for k in range(1, n+1):
        yield from combinations(range(n), k)


def graph_info(edges, selected):
    adj = defaultdict(set)
    deg = Counter()
    for i in selected:
        v, w = edges[i]
        deg.update((v, w))
        adj[v].add(w)
        adj[w].add(v)
    seen = set()
    components = 0
    for v in deg:
        if v in seen:
            continue
        todo = [v]
        seen.add(v)
        components += 1
        for u in todo:
            todo.extend(adj[u] - seen)
            seen.update(adj[u])
    return deg, components, len(selected)-len(deg)+components


def certificate(edges, colors):
    """Tree probabilities and weights on ordered same-side vertex pairs."""
    trees = {}
    weights = {}
    sides = [{v for v in range(4) if colors[v] == c} for c in (0, 1)]
    little, large = sorted(sides, key=len)
    if edges == K4:
        for i in range(4):
            t = tuple(j for j, e in enumerate(edges) if i in e)
            if len(little) == 1:
                trees[t] = Q(1, 2) if i in little else Q(1, 6)
            else:
                trees[t] = Q(1, 4)
        if len(little) == 1:
            weights = {(v, w): Q(1, 6) for v in large for w in large-{v}}
    else:
        assert edges == PAIRS
        for tree in product((0, 1), (2, 3), (4, 5)):
            trees[tree] = Q(1, 8)
        if len(little) == 1:
            u, = little
            v, w = sorted(large-{u ^ 1})
            weights = {(u ^ 1, v): Q(1, 2), (v, w): Q(1, 2), (w, v): Q(1, 2)}
    if len(little) == 2:
        weights = {(v, w): Q(1, 4) for s in sides for v in s for w in s-{v}}
    return trees, weights


def verify(edges, colors, trees, weights):
    assert sum(trees.values()) == 1
    assert all(t >= 0 for t in trees.values())
    for selected in trees:
        deg, components, cycles = graph_info(edges, selected)
        assert len(deg) == len(colors) and components == 1 and not cycles
    assert all(c >= 0 and v != w and colors[v] == colors[w]
               for (v, w), c in weights.items())
    lam = [sum(t for tree, t in trees.items() if i not in tree)
           for i in range(len(edges))]
    for i, (x, y) in enumerate(edges):
        if colors[x] != colors[y]:
            assert sum(t for (v, w), t in weights.items() if v in (x, y)) >= lam[i]
    checks = 0
    for selected in subsets(len(edges)):
        deg, components, cycles = graph_info(edges, selected)
        if min(deg.values()) < 2:
            continue
        edge_term = sum(lam[i] for i in selected)*Q(1, 2)
        vertex_term = sum(t for (v, w), t in weights.items() if v in deg and w not in deg)
        assert edge_term + vertex_term <= cycles
        checks += 1
    return checks


def bipartite_limit():
    """K3,3 has no spanning-tree distribution satisfying the graph test."""
    edges = list(product(range(3), range(3, 6)))
    cycles = []
    trees = []
    for selected in subsets(len(edges)):
        deg, components, r = graph_info(edges, selected)
        if components != 1 or len(deg) < 6:
            continue
        if not r:
            trees.append(set(selected))
        if set(deg.values()) == {2}:
            cycles.append(set(selected))
    assert len(cycles) == 6 and len(trees) == 81
    assert set(Counter(i for c in cycles for i in c).values()) == {4}
    for t in trees:
        assert sum(len(c-t) for c in cycles) == 16
    print("K3,3 trees", len(trees), "Hamiltonian cycles", len(cycles))


def check_map(rows, order):
    """Nullspace of the vertex sums for every x and the edge moments."""
    assert construct.dimension(rows) <= order
    layers = defaultdict(list)
    columns = []
    for p, q, *tail in rows:
        x = tuple(tail)
        e = (p, q)
        layers[e].append(x)
        col = {(0, p, x), (1, q, x)}
        col.update((2, e, pair) for pair in indicators(x, order-2))
        columns.append(col)
    assert not dependencies(columns)
    vertices = {(i, c) for e in layers for i, c in enumerate(e)}
    ix = dict(zip(vertices, range(len(vertices))))
    edges = [(ix[0, p], ix[1, q]) for p, q in layers]
    by_x = defaultdict(list)
    ell = []
    for i, e in enumerate(layers):
        ell.append(rank([indicators(x, order-2) for x in layers[e]]))
        for x in layers[e]:
            by_x[x].append(i)
    lhs = sum(graph_info(edges, js)[2] for js in by_x.values())
    forest = []
    for i in sorted(range(len(edges)), key=lambda j: -ell[j]):
        if not graph_info(edges, forest+[i])[2]:
            forest.append(i)
    assert lhs <= sum(ell[i] for i in range(len(edges)) if i not in forest)
    return lhs


def sample_maps():
    rng = Random(737)
    tests, total = 0, 0
    for a in (3, 4, 5):
        d = a+2
        # A binary lower ideal of dimension a and its random subsets.
        base = [x for x in product(range(2), repeat=d) if sum(x) <= a]
        for j in range(32):
            rows = {x for x in base if j == 0 or rng.randrange(8) < 6}
            total += check_map(rows, a)
            tests += 1
    from private_input import expanded
    for n in (156, 164):
        table = expanded(n, 2)
        for i, j in combinations(range(5), 2):
            rows = {(w[i], w[j])+tuple(w[k] for k in range(5) if k not in (i, j))
                    for w in table}
            total += check_map(rows, 3)
            tests += 1
    print("Moment maps", tests, "total dimension of cycle spaces", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    for name, edges in [("Complete", K4), ("Doubled", PAIRS)]:
        total = 0
        for colors in product((0, 1), repeat=4):
            total += verify(edges, colors, *certificate(edges, colors))
        print(name, "16 label partitions, checks", total)
    bipartite_limit()
    if args.test:
        sample_maps()

