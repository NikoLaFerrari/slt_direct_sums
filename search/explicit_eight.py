"""Two ordinary DS classes of dimension three whose product has dimension eight.

Run python search/explicit_eight.py with assertions enabled, from the project.
The optional argument is an alternative input file in the same format.
The C++ checker verify_eight.cpp reads the same data but expands all copies.
"""

from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import sys


def read(path):
    stream = iter(map(int, path.read_text().split()))

    def numbers(n):
        return tuple(next(stream) for _ in range(n))

    def matrix(width):
        return [numbers(width) for _ in range(next(stream))]

    m = next(stream)
    g, k = matrix(2), matrix(2)
    seed = matrix(3)
    strips = [(numbers(next(stream)), numbers(next(stream)))
              for _ in range(next(stream))]
    parts = [(next(stream), numbers(next(stream)), numbers(next(stream)))
             for _ in range(next(stream))]
    assert not list(stream)
    assert m >= 2 and seed and parts
    assert all(0 <= z < len(strips) for _, _, z in seed)
    return m, g, k, seed, strips, parts


def path_graph(old, parts, m, side):
    # At copy 0, each vertex except the global root None has a name and a
    # copy number. Edge indices in the path have their own copy numbers.
    graph = [((a, 0), (b, 0)) for a, b in old]
    path = []
    last = None

    def connect(first):
        path.append((len(graph), 0))
        graph.append((last, first))

    for part in parts:
        shift = part[0] % m
        segment = part[1 + side]
        a, b = old[segment[0]]
        if len(segment) > 1 and a in old[segment[1]]:
            a, b = b, a
        connect((a, shift))
        for j in segment:
            path.append((j, shift))
            assert a in old[j]
            a = sum(old[j]) - a
        last = (a, shift)
    connect((0, 0))
    assert all(a != b for a, b in graph)
    assert len(set(path)) == len(path)
    return graph, path


def generate(data):
    """Build the representatives with color in copy 0."""
    m, g, k, seed, strips, parts = data
    G, S = path_graph(g, parts, m, 0)
    K, T = path_graph(k, parts, m, 1)
    cells = [((e, 0), (f, 0), z) for e, f, z in seed]
    for z, (left, right) in enumerate(strips):
        cells.extend((e, f, z) for e, f in product(S, T))
        cells.extend((e, (f, 0), z) for e, f in product(S, right))
        cells.extend(((e, 0), f, z) for e, f in product(left, T))
    assert len(set(cells)) == len(cells)
    return m, G, K, cells


def endpoints(graph, edge, m):
    name, offset = edge
    for v in graph[name]:
        if v is None:
            yield None
        else:
            yield v[0], (v[1] + offset) % m


def frequent(cells, keys):
    counts = Counter(k for c in cells for k in keys(c))
    return counts and min(counts.values()) >= 2


def deletion(rows, keys):
    """Simultaneous deletion by occurrences of the required line keys."""
    lines = defaultdict(set)
    for row in rows:
        for key in keys(row):
            lines[key].add(row)
    todo = {next(iter(line)) for line in lines.values() if len(line) == 1}
    remaining = set(rows)
    history = [len(remaining)]
    while todo:
        remaining.difference_update(todo)
        new = set()
        for row in todo:
            for key in keys(row):
                line = lines[key]
                line.remove(row)
                if len(line) == 1:
                    new.update(line)
        todo = new & remaining
        history.append(len(remaining))
    return history


def verify(m, G, K, cells):
    def nonroot(cell):
        e, f, z = cell
        for x in endpoints(G, e, m):
            if x is not None:
                yield 0, f, z, x
        for y in endpoints(K, f, m):
            if y is not None:
                yield 1, e, z, y

    # Every check here retains either a color or an edge. Its copy index
    # specifies a unique translate of each representative on the line.
    assert frequent(cells, nonroot)
    W = Counter((e, f, (b - a) % m) for (e, a), (f, b), z in cells)
    assert min(W.values()) >= 2
    print("Colored cells", m * len(cells), "marginal rows", 16 * m * len(cells))
    print("Joint rows", 64 * (m * len(cells)) ** 2)
    print("Edge pairs by number of colors", dict(sorted(
        (s, n * m) for s, n in Counter(W.values()).items())))

    def grid_keys(pair):
        e, f, delta = pair
        # The fixed second edge is at copy 0 for a first-edge move.
        for x in endpoints(G, (e, -delta), m):
            yield 0, f, x
        # The fixed first edge is at copy 0 for a second-edge move.
        for y in endpoints(K, (f, delta), m):
            yield 1, e, y

    history = deletion(W, grid_keys)
    print("Grid", m * len(W), "pairs,", len(history) - 1, "rounds")
    assert history[-1] == 0
    for side, graph in enumerate((G, K)):
        P = {(c[side], c[2]) for c in cells}

        def palette_keys(pair):
            (e, a), z = pair
            yield 0, e  # The color can change to one in a different copy.
            for x in endpoints(graph, (e, a), m):
                yield 1, z, x

        history = deletion(P, palette_keys)
        print("Graph", side + 1, "with color", m * len(P), "pairs,",
              len(history) - 1, "rounds")
        assert history[-1] == 0
    print("All checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all tests are enabled.")
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("eight.dat")
    verify(*generate(read(source)))

