"""Check the spanning condition and count the components in marked_squares.pdf.

Input JSON uses fields "rows", "marks", and "a" (default 3). The mark list has
one zero-based input index per row, in the supplied order. Run without -O.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path
import argparse
import json
import random


def rank(columns):
    pivots = {}
    for value in columns:
        while value:
            k = value.bit_length()
            if k not in pivots:
                pivots[k] = value
                break
            value ^= pivots[k]
    return len(pivots)


def groups(rows, inputs):
    classes = defaultdict(list)
    for v, w in enumerate(rows):
        classes[tuple(w[i] for i in inputs)].append(v)
    return list(classes.values())


def indicators(rows, h, a):
    """Use every indicator compatible with the supplied marks."""
    for k in range(min(a, len(rows[0]))+1):
        for inputs in combinations(range(len(rows[0])), k):
            for block in groups(rows, inputs):
                if h is None or all(h[v] in inputs for v in block):
                    yield sum(1 << v for v in block)


def geometry(rows, h):
    n = len(rows[0])
    external = [{} for w in rows]
    active = [0 for w in rows]
    regular = True
    for i in range(n):
        for block in groups(rows, [j for j in range(n) if i != j]):
            for v in block:
                active[v] += int(len(block) > 1)
            if any(h[v] == i for v in block):
                if len(block) < 2 or not all(h[v] == i for v in block):
                    regular = False
            elif len(block) > 1:
                if len(block) != 2:
                    regular = False
                    continue
                v, w = block
                external[v][i] = w
                external[w][i] = v
    return external, active, regular


def components(graph, colors, h=None):
    """If h is set, keep only the components full for colors."""
    unseen = set(range(len(graph)))
    while unseen:
        v = unseen.pop()
        block = [v]
        full = True
        for w in block:
            for i in colors:
                z = graph[w].get(i)
                if z is None:
                    if h is not None and h[w] != i:
                        full = False
                elif z in unseen:
                    unseen.remove(z)
                    block.append(z)
        if full:
            yield block


def generators(graph, h, i):
    for v, edges in enumerate(graph):
        if h[v] == i:
            yield 1 << v
        elif i in edges and v < edges[i]:
            yield (1 << v) | (1 << edges[i])


def counts(graph, h, n, cross_check=False):
    """Count all pair components, whether or not a spanning family exists."""
    pairs = paths = lost = middle = squares = excess = mixed = cycles = 0
    switches = sum(h[v] != h[w] for v, adj in enumerate(graph)
                   for w in adj.values() if v < w)
    dimensions = [list(generators(graph, h, i)) for i in range(n)]
    for i, j in combinations(range(n), 2):
        full = list(components(graph, (i, j), h))
        pairs += len(full)
        if cross_check:
            q = rank(dimensions[i]) + rank(dimensions[j])
            assert len(full) == q - rank(dimensions[i]+dimensions[j])
        for block in full:
            ends = [v for v in block if h[v] in (i, j)]
            if ends:
                assert len(ends) == 2
                paths += 1
                middle += len(block)-2
            else:
                cycles += 1
                size = len(block)
                assert size >= 4 and size % 2 == 0
                squares += int(size == 4)
                excess += max(0, size-6)
                mixed += int(len({h[v] for v in block}) > 1)
    # Count failed pairs independently, including failure at a remote vertex.
    failed = 0
    for i, j in combinations(range(n), 2):
        for block in components(graph, (i, j)):
            if all(all(t == h[v] or t in graph[v] for t in (i, j))
                   for v in block):
                continue
            for v in block:
                if i in graph[v] and j in graph[v]:
                    failed += 1
                if h[v] == i and j in graph[v] or h[v] == j and i in graph[v]:
                    lost += 1
    assert 2*paths+lost == sum(map(len, graph))
    assert 2*middle >= 2*switches-lost
    assert sum(comb(len(L), 2) for L in graph) == (
        6*cycles - 2*squares + excess + middle + failed)
    if max(map(len, graph)) <= 4:
        assert 4*mixed <= 4*switches+lost
    return dict(pairs=pairs, B=paths, C=cycles, s=switches, M0=lost, L=middle,
                D=failed, X=excess, q4=squares, mixed=mixed)


def check(rows, h, a):
    n = len(rows[0])
    if a < 2 or any(len(w) != n for w in rows):
        raise ValueError("Check a and the row lengths")
    if len(set(rows)) != len(rows) or len(h) != len(rows):
        raise ValueError("Supply one mark per distinct row")
    if any(not (0 <= i < n) for i in h):
        raise ValueError("Invalid input index")
    graph, active, regular = geometry(rows, h)
    dim = rank(indicators(rows, h, a))
    N = len(rows)
    print("Rows", N, "rank with proposed marks", dim,
          "activity histogram", dict(Counter(active)))
    if dim < N or min(active) < 2*a-1:
        print("Spanning or activity hypothesis fails for this proposal.")
        return False
    assert regular and all(d == 2*a-1 for d in active)
    result = counts(graph, h, n)
    print("Component counts", result)
    assert a >= 3
    assert result["pairs"] == comb(a, 2)*N
    assert 2*result["q4"] == ((a-1)*(a-3)*N+3*result["M0"]+
                              result["X"]+result["L"]+result["D"])
    local = [{i: w for i, w in L.items() if h[v] == h[w]}
             for v, L in enumerate(graph)]
    parts = list(components(local, range(n)))
    estimate = 0
    for block in parts:
        ell = 1+sum(len({rows[v][i] for v in block})-1 for i in range(n))
        estimate += 1+(a-2)*ell
    assert result["s"] >= estimate
    if a == 3:
        b = len(parts)
        residual = N-result["s"]+b-result["C"]+result["mixed"]
        assert residual >= 0 and 4*residual+result["M0"] <= 4*b
        print("Constant-mark components", b, "total remaining cycle rank", residual)
    return True


def test():
    import construct
    from switch_graphs import one_switch
    triples = one_switch()

    rng = random.Random(901)
    # Test the indicator ranks against a dense elimination on small tables.
    def dense(columns, m):
        mat = [[v >> j & 1 for j in range(m)] for v in columns]
        used = 0
        for j in range(m):
            p = next((p for p in range(used, len(mat)) if mat[p][j]), None)
            if p is None:
                continue
            mat[p], mat[used] = mat[used], mat[p]
            for k in range(used+1, len(mat)):
                if mat[k][j]:
                    mat[k] = [x^y for x, y in zip(mat[k], mat[used])]
            used += 1
        return used

    for t in range(100):
        n = rng.randint(2, 5)
        rows = rng.sample(list(product(range(3), repeat=n)), rng.randint(2, min(22, 3**n)))
        h = [rng.randrange(n) for w in rows]
        a = rng.choice((2, 3))
        data = list(indicators(rows, h, a))
        assert rank(data) == dense(data, len(rows))
        if construct.dimension(rows) <= a:
            assert rank(indicators(rows, None, a)) == len(rows)

    # Sample induced, marked subgraphs of binary cubes. Keep an edge
    # precisely when neither endpoint has the color of that edge as mark.
    totals = Counter()
    for _ in range(240):
        n = rng.randint(3, 5)
        ids = {x: j for j, x in enumerate(rng.sample(range(1 << n),
                                                    rng.randint(4, 1 << n)))}
        h = [rng.randrange(n) for x in ids]
        graph = [{i: ids[x ^ (1 << i)] for i in range(n)
                  if x ^ (1 << i) in ids and i != h[v]
                  and i != h[ids[x ^ (1 << i)]]} for x, v in ids.items()]
        totals.update(counts(graph, h, n, True))
    # Products of two alternating polygons have four edges per vertex.
    # The marks on the two spare colors are independent of the graph.
    for r, t in product((4, 6, 8, 10), (4, 6, 8, 10)):
        graph = []
        for i, j in product(range(r), range(t)):
            graph.append({i % 2: ((i+1) % r)*t+j,
                          1-i % 2: ((i-1) % r)*t+j,
                          2+j % 2: i*t+(j+1) % t,
                          3-j % 2: i*t+(j-1) % t})
        h = [rng.choice((4, 5)) for _ in graph]
        stats = counts(graph, h, 6, True)
        assert stats["C"] == r*t+r+t
        assert stats["X"] == max(0, r-6)*t+max(0, t-6)*r
        assert stats["q4"] == r*t+(r == 4)*t+(t == 4)*r
        totals.update(stats)
    print("100 rank tests and 256 abstract graph tests passed.")
    print("Aggregate counts in the graph tests", dict(totals))
    # A proposal on an actual rank-two marginal. The first input always moves.
    rows = [((i, a), x if i == 0 else 0, x if i else 0, z)
            for a, x, z in triples for i in range(2)]
    assert len(rows) == 32 and construct.dimension(rows) == 2
    assert not check(rows, [0]*len(rows), 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test", action="store_true")
    p.add_argument("file", type=Path, nargs="?")
    args = p.parse_args()
    if args.test:
        test()
    if args.file is not None:
        obj = json.loads(args.file.read_text())
        from construct import freeze
        check([freeze(w) for w in obj["rows"]], obj["marks"], obj.get("a", 3))
    if args.file is None and not args.test:
        p.error("Supply --test or a JSON file")

