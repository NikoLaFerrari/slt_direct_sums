"""Verify the obstruction example in cross_rank_ds.tex. Python standard library only."""
from collections import Counter
from itertools import combinations

# The three groups have indices 0..4, 5..9 and 10..14.
adjacency = (
    (6, 7, 9, 14), (6, 8, 10, 11), (6, 8, 9, 14), (5, 10, 12, 13),
    (9, 10, 12, 14), (10, 11, 14), (13,), (11, 12, 13),
    (11, 12), (13,),
)


def pair_peel(rows, i, j, k):
    graph = {(row[i], row[j]) for row in rows}
    trace = []
    while graph:
        left = Counter(x for x, _ in graph)
        right = Counter(y for _, y in graph)
        d, v, side = min((n, v, side) for side, degrees in enumerate(
            (left, right)) for v, n in degrees.items())
        assert d <= k
        trace.append((side, v, d))
        graph = {e for e in graph if e[side] != v}
    return trace


def example():
    edges = [(i, j) for i, neighbors in enumerate(adjacency) for j in neighbors]
    assert len(edges) == len(set(edges)) == 30
    assert all(0 <= i//5 < j//5 < 3 for i, j in edges)
    degree = Counter(t for e in edges for t in e)
    assert degree == Counter({i: 4 for i in range(15)})
    rows = {tuple(v if i == u//5 else u for i in range(3))
            for a,b in edges for u,v in ((a,b), (b,a))}
    assert len(rows) == 60
    lengths = [pair_peel(rows, i, j, 2) for i,j in combinations(range(3), 2)]
    print("Deleting vertices on each projection", [len(t) for t in lengths])
    for tr in lengths:
        print("  ", " ".join(f"{'LR'[d]}{v}" for d, v, _ in tr))
    def rest(x, i):
        return x[:i] + x[i+1:]
    sizes = [Counter(rest(x, i) for x in rows) for i in range(3)]
    def counts(x):
        return tuple(sorted(c[rest(x, i)] for i,c in enumerate(sizes)))
    assert all(counts(x) == (1,2,4) for x in rows)
    # After fixing any one value a line of four in another direction survives.
    for i in range(3):
        pairs = [(value, j) for value in {x[i] for x in rows} for j in range(3) if j != i
                 and any(x[i] == value and sizes[j][rest(x, j)] == 4 for x in rows)]
        assert len({v for v,_ in pairs}) == 10
    score = max(sum(min(7, 2*d) for d in counts(x)) for x in rows)
    assert score == 13 < (3-1)*7
    print("60 rows, rank-two dimension one, every label lies on a line of four.")
    print("Largest weighted sum at s = 7 is", score)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    example()
