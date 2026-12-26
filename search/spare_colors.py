"""Local and arithmetic checks for spare_colors.tex. Python 3, standard library.

Run from the project root with python3 -B search/spare_colors.py.
No tuples from the full high-power products are stored.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial
from matched_pairs import EDGES, COLORS, peel, project


def fan(k, t):
    hub = t
    return ([(i, i+1) for i in range(t-1)]
            + [(i, hub) for i in range(t)
               for _ in range(k - int(0 < i < t-1))])


def local(q, i, edge):
    return [(z, tag, slot) for z, palette in zip((q+i, *edge), COLORS)
            for tag in palette for slot in EDGES[tag-1]]


def marginal(t):
    q = t+1
    edges = fan(2, t)
    n = 2*len(edges)+2
    rows = {(v,) + (0,)*(n-1) for v in range(q)}
    for i, edge in enumerate(edges):
        for z, a, end in local(q, i, edge):
            rows.add((z,) + (0, 0)*i + (a, end) + (0, 0)*(len(edges)-i-1) + (0,))
    assert {len(x) for x in rows} == {n}
    assert (n, len(rows)) == {4: (20, 221), 5: (24, 270)}[t]
    tests = 0
    for triple in combinations(range(n), 3):
        assert not peel(project(x, triple) for x in rows)
        tests += 1
    square = set(product(edges[0], (5, 6)))
    assert square <= {project(x, (0, 1)) for x in rows}
    assert peel(square) == square
    print(len(rows), "functions on", n, "inputs, square present,", tests, "empty triple cores")


def moves(t):
    """Freeze all other owners. Test every edge with every order of spares."""
    q = t+1
    tests = 0
    for i, edge in enumerate(fan(2, t)):
        rows = set()
        for spares in permutations(range(q), t):
            for j in range(q):
                pre, post = (0,)*j, (0,)*(q-j-1)
                for z, tag, slot in local(q, i, edge):
                    rows.add((pre+(tag,)+post, pre+(slot,)+post,
                              *spares[:j], z, *spares[j:]))
        assert len(rows) == 24*q*factorial(q)
        for j in range(q+2):
            lines = Counter(row[:j] + row[j+1:] for row in rows)
            assert min(lines.values()) >= 2
            tests += len(rows)
    print(tests, "local move checks with", t, "spares")


def deletions():
    num = 0
    for k, t in product(range(1, 7), range(2, 10)):
        edges = fan(k, t)
        assert len(edges) == k*t+1
        for size in range(2, t+2):
            for subset in combinations(range(t+1), size):
                degree = Counter(v for e in edges if set(e) <= set(subset) for v in e)
                if size == t+1:
                    assert min(degree[v] for v in subset) == k+1
                    for a, b in edges:
                        assert min(degree[a], degree[b]) <= k+1
                        num += 1
                else:
                    assert min(degree[v] for v in subset) <= k
                num += 1
    print(num, "induced vertex and edge deletion checks")


def cycles():
    # Up to relabeling one may fix the initial directed link. Instead
    # canonicalize the whole cycle to keep all named vertex arrangements.
    for n in range(2, 5):
        unique = set()
        for x in permutations(range(4), n):
            for y in permutations(range(4), n):
                unique.add(frozenset((x[(j+delta) % n], y[j])
                                     for j in range(n) for delta in (0, 1)))
        yield from unique


def four_colors():
    """Test 3S+u <= 8b for b=2 on all simple vertex cycles and every row.

    A name is a single edge in one copy or a matched pair across copies.
    For the given row a name hit h times contributes 3-h to 3S+u-8.
    An exact maximum-weight matching with singletons tests all assignments.
    """
    edges = list(combinations(range(4), 2)) + [(0, 1), (2, 3)]
    def incident(v):
        return {i for i, e in enumerate(edges) if v in e}
    for v in range(4):
        for w in set(range(4)) - {v}:
            share = incident(v) & incident(w)
            assert len(share) == (2 if w == (v ^ 1) else 1)
            assert len(incident(w) - incident(v)) <= 3
            if len(share) == 2:
                assert all(edges[i] not in [(0, 1), (2, 3)]
                           for i in incident(w) - incident(v))
    tests = 0
    for cycle in cycles():
        options = {}
        # 8 stands for absence. A name has to be covered on the whole cycle.
        for i, a in enumerate(edges+[()]):
            options[i] = [(j, b) for j, b in enumerate(edges+[()])
                          if all(x in a or y in b for x, y in cycle)]
        for x, y in cycle:
            @lru_cache(maxsize=None)
            def best(i, used):
                if i == 8:
                    return sum(2 for j, b in options[8] if not used & (1 << j))
                val = best(i+1, used)
                for j, b in options[i]:
                    bit = (1 << j) if j < 8 else 0
                    if not used & bit:
                        val = max(val, 3 - int(x in edges[i]) - int(y in b)
                                  + best(i+1, used | bit))
                return val
            assert 8+best(0, 0) <= 16
            tests += 1
    print(tests, "marked rows on all two-copy simple cycles, four-color inequality")


def rounding():
    count = 0
    for k, t in product(range(3, 10), range(2, 12)):
        def F(b):
            return (k+1)*b+b//t
        def bound(loss):
            return F(loss//2)+2*(loss % 2)
        for loss in range(120):
            assert bound(loss+1)-bound(loss) >= 2
            assert bound(loss)*2*t <= loss*((k+1)*t+1)
            assert all(F(b)+2*(loss-2*b) <= bound(loss) for b in range(loss//2+1))
        for w in range(1, 50):
            for j in range(F(w+1)-F(w)):
                upper = 2*w+min(j, 2)
                lower = next(d for d in range(upper+1) if bound(d) >= F(w)+j)
                assert upper-lower == int(j == 2)
                count += 1
    print(count, "integer rounding checks")


def previous(r):
    gains = set()
    for t in range(2, r+1):
        block = 2*t+3
        s = r % block
        gains.update([r//t, r-(r+t-1)//t, r-2*(r//(t+1))-min(2, r%(t+1)),
                      r-4*(r//block)-2*(s//(t+1))-min(2, s%(t+1))])
    return gains


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for t in [4, 5]:
        r = 3*t+2
        marginal(t)
        moves(t)
        gains = previous(r)
        assert set(range(1, r)) - gains == {t+1}
        print("Previous positive gains at", r, sorted(gains - {0}),
              "new dimension", 2*r+t+1)
    deletions()
    four_colors()
    rounding()
    print("All checks passed.")

