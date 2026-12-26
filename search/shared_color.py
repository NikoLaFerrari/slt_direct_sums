"""Two constructions for the switch criterion, with a graph checker.

Run python search/shared_color.py --test with Python 3.10+ and assertions.
Graphs may have parallel edges. Edge numbers, not endpoint pairs, are labels.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import construct
import switch_graphs as sw


FOUR = list(combinations(range(4), 2))
D = {0, 2, 3, 5}
R = {(e, f) for e, row in enumerate((
    ".#.###", "#.##.#", ".####.", "####.#", "#.#.#.", "##.#.."))
    for f, letter in enumerate(row) if letter == "#"}
PATHS = [(0,), (1, 3), (1, 5, 4), (2, 4), (2, 5, 3)]
COVER = [(0, 1), (0, 2), (1, 0), (1, 4), (2, 0), (3, 3), (4, 1)]


def strip(rows, keys):
    """Simultaneous deletion, with keys identifying required alternatives."""
    rows = set(rows)
    history = [len(rows)]
    incident = {x: tuple(keys(x)) for x in rows}
    while rows:
        counts = Counter(k for x in rows for k in incident[x])
        keep = {x for x in rows if all(counts[k] > 1 for k in incident[x])}
        if keep == rows:
            break
        rows = keep
        history.append(len(rows))
    return rows, history


def grid(G, K, cells, skip_g=(), skip_k=()):
    def keys(cell):
        e, f = cell
        for x in G[e]:
            if x not in skip_g:
                yield 0, x, f
        for y in K[f]:
            if y not in skip_k:
                yield 1, y, e
    return strip(cells, keys)


def palette(G, colored):
    def keys(pair):
        e, z = pair
        yield 0, e
        for x in G[e]:
            yield 1, x, z
    return strip(colored, keys)


def corners(G, K, cells):
    return {(e, x, f, y, z) for e, f, z in cells
            for x in G[e] for y in K[f]}


def graph_counts(G, K, cells):
    """Check all ordinary moves, count colors, and test both types of projection."""
    xy = defaultdict(set)
    for e, f, z in cells:
        xy[z].add((e, f))
    for piece in xy.values():
        assert grid(G, K, piece, {0}, {0})[0] == piece
    count = Counter((e, f) for e, f, z in cells)
    uncolored = grid(G, K, count)[0]
    px = palette(G, {(e, z) for e, f, z in cells})[0]
    py = palette(K, {(f, z) for e, f, z in cells})[0]
    return Counter(count.values()), len(uncolored), len(px), len(py)


def gate_test():
    assert len(R) == 23
    assert {e for e, f in R if sum((e, j) in R for j in (0, 1, 2)) == 1} == {0}
    assert R == {(j, i) for i, j in R}
    assert grid(FOUR, FOUR, R, {0}, {0})[0] == R
    assert grid(FOUR, FOUR, R, (), {0})[1] == [
         23, 22, 21, 20, 17, 14, 10, 6, 1, 0]
    assert grid(FOUR, FOUR, R, {1}, {1})[1] == [23, 21, 19, 14, 6, 0]
    for v in R:
        assert not grid(FOUR, FOUR, R - {v}, {0}, {0})[0]
    for path in PATHS:
        x = 0
        for e in path:
            assert x in FOUR[e]
            x = sum(FOUR[e])-x
        assert x == 1
    assert R == set().union(*(set(product(PATHS[i], PATHS[j])) for i, j in COVER))
    for x in (0, 1):
        assert {e for e, f in R if x in FOUR[f]} == set(range(6))
    print("23 cells, seven path rectangles, all 23 single omissions checked")


def attach(edges, vertices):
    start = len(edges)
    edges.extend((vertices[i], vertices[j]) for i, j in FOUR)
    return list(range(start, start+6))


def bounded(L):
    """The graph of the first factor has root 0. So does the second."""
    assert L >= 1
    G = []
    used = {}
    K = [(j, j+1) for j in range(L)]
    cells = set()
    for z, cycle in enumerate(((2, 4, 1, 5), (2, 3, 1, 5), (0, 3, 1, 4))):
        def edge(a, b, share=True):
            pair = tuple(sorted((a, b)))
            if share and pair in used:
                return used[pair]
            e = len(G)
            G.append(pair)
            if share:
                used[pair] = e
            return e

        A = [edge(cycle[u], cycle[v], k in D)
             for k, (u, v) in enumerate(FOUR)]
        tail = [edge(0, 3+z), edge(3+z, 2)] if z < 2 else []
        Q = set(tail) | {A[k] for k in D}
        B = attach(K, (L, L+3*z+1, L+3*z+2, L+3*z+3))
        cells.update((A[i], B[j], z) for i, j in R)
        cells.update((e, B[j], z) for e in tail for j in D)
        cells.update((e, f, z) for e in Q for f in range(L))
    return G, K, cells


def check_bounded(L, explicit=False):
    G, K, cells = bounded(L)
    assert len(G) == 14 and len(K) == L+18
    assert len(cells) == 85+16*L
    assert graph_counts(G, K, cells) == ({1: 85, 2: 8*L}, 0, 0, 0)
    T = corners(G, K, cells)
    assert sw.no_four(T)
    H = list(sw.expand(T, 2))
    assert construct.active_counts(H) == {4: 1360, 5: 256*L}
    assert construct.dimension(H) == 3
    if explicit:
        check_extension(H)
    print(f"L={L}, {len(cells)} colored cells, {len(H)} rows, dimension three")


def check_extension(H):
    """Check that omitting any terminal cell clears its entire gate.

    Deletion here uses a threshold of four moves in the actual marginal.
    A gate has a fixed color and fixed slot assignments.
    """
    from collections import deque
    n = len(H)
    lines = defaultdict(list)
    for t, w in enumerate(H):
        for j in range(7):
            lines[j, w[:j]+w[j+1:]].append(t)
    graph = [[] for _ in H]
    for group in lines.values():
        if len(group) > 1:
            for t in group:
                graph[t].append(group)
    def deleted(t):
        degree = [len(a) for a in graph]
        todo = deque([t])
        drop = set()
        scheduled = {t}
        while todo:
            u = todo.popleft()
            drop.add(u)
            for group in graph[u]:
                rest = [v for v in group if v not in drop]
                if len(rest) == 1:
                    v = rest[0]
                    degree[v] -= 1
                    if degree[v] < 4 and v not in scheduled:
                        todo.append(v)
                        scheduled.add(v)
        return drop
    # In a fixed orientation the gate is minimal under its own required
    # moves. Check every omission by ordinary deletion in the full class.
    L = (n-1360)//256
    for z, i, j in product(range(3), range(2), range(2)):
        indices = {t for t, w in enumerate(H) if w[0][0] == i and w[3][0] == j
                   and w[6] == z and w[3][1] >= L}
        assert len(indices) == 4*(23 + (8 if z < 2 else 0))
        if z < 2:
            tails = tail_numbers(z)
            indices = {t for t in indices if H[t][0][1] not in tails}
        assert len(indices) == 4*23
        for t in indices:
            assert indices <= deleted(t)
        shadow = {tuple(H[t][j0] for j0 in (0, 1+i, 4+j)) for t in indices}
        assert construct.peel(shadow)


def tail_numbers(z):
    G, _, _ = bounded(1)
    return {i for i, v in enumerate(G) if v in ((0, 3+z), (2, 3+z))}


def arms(k, side):
    m = 16*k
    n = m//2
    colors = list(product(range(2), range(2), range(2), range(2), range(k)))
    indices = [0, 0]
    arms = [[1+h*n+j for j in range(n)] + [m+1] for h in range(2)]
    G = [(0, a[0]) for a in arms]
    for a in arms:
        for i in range(n):
            G.extend([(a[i], a[i+1])]*2)
    def number(h, j, b):
        return 2+2*(h*n+j)+b
    pieces = []
    for z in colors:
        h, b = z[2*side:2*side+2]
        j = indices[h]
        indices[h] += 1
        edges = {1-h, number(h, j, 0), number(h, j, 1)}
        edges.update(number(1-h, i, b) for i in range(n))
        edges.update(number(h, i, b) for i in range(j+1, n))
        assert len(edges) == m+2-j
        pieces.append(edges)
    assert indices == [n, n]
    return G, pieces


def check_arms(k, extra=False):
    G, A = arms(k, 0)
    K, B = arms(k, 1)
    cells = {(e, f, z) for z in range(len(A)) for e in A[z] for f in B[z]}
    count, core, p, q = graph_counts(G, K, cells)
    assert p == q == 0
    assert core == len(G)*len(K) == sum(count.values())
    assert min(count) == k
    print(f"k={k}, {len(cells)} cells, {core} uncolored, minimum {min(count)}")
    print(f"{16*len(cells)} rows, {64*len(cells)**2} joint rows")
    if extra:
        for H in [G, K]:
            assert all(len(set(e)) == 2 for e in H)
        for i in (0, 1):
            table = {(e, x, z) for z, part in enumerate((A, B)[i])
                     for e in part for x in G[e]}
            assert not construct.peel(table)
            assert construct.dimension(list(sw.expand(table, 1))) == 2
        T = corners(G, K, cells)
        assert not sw.no_four(T)
        assert not any(construct.peel(v) for v in sw.parts(T).values())
        assert len(sw.uncolored(T)) == 4*core


def distance(r, s, L):
    m = 2*L-1
    return min(m-abs(r-s), 2*m-r-s)


def layers(L, explicit=False):
    """Check the peeling schedule by simulating both path coordinates."""
    path = range(2*L)
    current = set(product(path, repeat=2))
    t = 0

    def other(r):
        return r+1 if r % 2 else r-1

    while current:
        keep = {(r, s) for r, s in current
                if (r ^ 1, s) in current and (r, s ^ 1) in current
                and ((r, s) == (0, 0) or (other(r), s) in current
                     or (r, other(s)) in current
                     or (other(r), other(s)) in current)}
        assert current - keep == {(r, s) for r, s in current if distance(r, s, L) == t}
        current = keep
        t += 1
    assert t == 2*L
    if explicit:
        # Enumerate the actual rows of the two path blocks with opposite
        # slot assignments and compare their deletion times.
        words = {}
        for r, s in product(path, repeat=2):
            for j in (0, 1):
                X = sw.put(r//2, (r+1)//2, j)
                Y = sw.put(s//2, (s+1)//2, 1-j)
                words[tuple(zip(X, Y))] = distance(r, s, L)
        live = set(words)
        for t in path:
            counts = [Counter(w[:i]+w[i+1:] for w in live) for i in range(3)]
            keep = {w for w in live if all(c[w[:i]+w[i+1:]] > 1
                                           for i, c in enumerate(counts))}
            assert live - keep == {w for w in live if words[w] == t}
            live = keep
        assert not live


def first_step(L=1):
    """Simultaneous first step on the full product via bit sets."""
    G, K, cells = bounded(L)
    H = list(sw.expand(corners(G, K, cells), 2))
    left = [w + (0,) for w in H]
    right = [w[:-1] + (0, w[-1]) for w in H]
    bits = [(1 << len(H))-1]*len(H)
    for i in range(8):
        joint = construct.Product(left, right)
        joint.step(construct.lines(left, i), construct.shift_masks(right, i))
        bits = [x & y for x, y in zip(bits, joint.bits)]
    valid = defaultdict(int)
    for j, w in enumerate(H):
        if w[3][1] < L:
            valid[1-w[0][0], 1-w[3][0]] |= 1 << j
    for v, w in zip(bits, H):
        assert v == (valid[w[0][0], w[3][0]] if w[3][1] < L else 0)
    assert sum(v.bit_count() for v in bits) == 4*(64*L)**2
    print(f"Simultaneous first step checked on {len(H)**2} joint rows")



def test_graphs():
    rng = Random(257)
    for _ in range(100):
        G, K = ([(0, 1), (1, 2), (2, 0), (1, 3), (3, 0)], FOUR)
        cells = {(e, f, z) for e, f, z in product(range(5), range(6), range(3))
                 if rng.randrange(3) == 0}
        T = corners(G, K, cells)
        L = {(e, x, z) for e, f, z in cells for x in G[e]}
        assert bool(construct.peel(L)) == bool(palette(G, {(e, z) for e, f, z in cells})[0])
        assert bool(construct.peel(sw.uncolored(T))) == bool(grid(G, K, {(e, f) for e, f, z in cells})[0])


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--test", action="store_true")
    args = p.parse_args()
    gate_test()
    check_arms(2, args.test)
    for L in (1, 5, 31):
        check_bounded(L, args.test and L == 1)
    if args.test:
        check_arms(3)
        check_bounded(111)
        first_step()
        for L in range(1, 21):
            layers(L, True)
        test_graphs()
        print("All checks passed.")

