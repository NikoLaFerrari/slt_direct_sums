"""Finite checks for triangle_free.tex. Run python3 -B search/triangle_free.py.

The power lower bounds are checked one active pair at a time, with all
roles and all vertices. No global table of product functions is stored.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from matched_pairs import peel, project
from spare_colors import local, previous


def examples():
    yield "K33", 6, list(product(range(3), range(3, 6))), 34, [0, 1, 2, 4, 6, 9]
    k4 = list(combinations(range(4), 2))
    yield "G4", 4, (k4 * 2)[:-1], 38, [0, 2, 6, 11]
    yield "G5", 5, list(combinations(range(5), 2))+[(0, 1)], 39, [0, 2, 4, 7, 11]
    yield "G14", 4, k4 * 2+[(0, 1), (2, 3)], 47, [0, 3, 7, 14]


def edges_and_moves(q, edges):
    n = 2*len(edges)+2
    table = {(v,)+(0,)*(n-1) for v in range(q)}
    num = 0
    for i, edge in enumerate(edges):
        block = local(q, i, edge)
        assert len(set(block)) == 24
        table.update((c,)+(0,)*(2*i)+(a, u)+(0,)*(n-3-2*i) for c, a, u in block)
        rows = set()
        for w in permutations(range(q), q-1):
            for j in range(q):
                pre, post = (0,)*j, (0,)*(q-j-1)
                for c, a, u in block:
                    rows.add((pre+(a,)+post, pre+(u,)+post, *w[:j], c, *w[j:]))
        assert len(rows) == q * factorial(q) * 24
        for position in range(q+2):
            lines = Counter(row[:position]+row[position+1:] for row in rows)
            assert min(lines.values()) >= 2
            num += len(rows)
    assert len(table) == q + 24*len(edges) and {len(x) for x in table} == {n}
    square = set(product(edges[0], (5, 6)))
    assert square <= {project(x, (0, 1)) for x in table} and peel(square) == square
    triples = 0
    for triple in combinations(range(n), 3):
        assert not peel(project(x, triple) for x in table)
        triples += 1
    print(len(table), "functions,", n, "inputs,", triples, "triples,", num, "local moves")
    return triples, num


def degree_checks(q, edges, c):
    count = 0
    assert len(c) == q
    for size in range(2, q+1):
        for vertices in combinations(range(q), size):
            available = [e for e in edges if e[0] in vertices and e[1] in vertices]
            for k in range(len(available)+1):
                for sub in combinations(available, k):
                    degree = Counter(v for e in sub for v in e)
                    delta = min(degree[v] for v in vertices)
                    for i in range(1, q):
                        if k <= c[i] + 1:
                            assert delta <= c[i]-c[i-1]
                    count += 1
    print(count, "subgraphs checked for the recursion", c)
    return count


def power_upper(name, q, edges, dimension, c):
    """Check all numerical alternatives after the structural reductions."""
    r = len(edges)+q
    assert dimension == 2*len(edges)+(r-1)+2
    gain = dimension-2*r
    assert gain in set(range(1, r)) - previous(r)
    count = 0
    for loss in range(3*r-dimension):
        for h in range(loss+1):
            for b in range((loss-h)//2+1):
                for e in range(loss-h-2*b+1):
                    for double in range(e+1):
                        for single in range(c[b]+1):
                            count += 1
                            if not b and double:
                                continue
                            if 2*(r-h-b-single) > 3*e+double:
                                continue
                            if name == "K33":
                                if single+double > 3*b or 5*single+2*double > 9*b:
                                    continue
                                assert 2*(r-h) <= 3*(2*b+e)
                                # In equality, all contacts go to the two
                                # selected component types. There can be no
                                # 3-actor component by the girth proposition.
                                if 2*(r-h) == 3*(2*b+e):
                                    assert (single, double) == (b, 2*b)
                                    if r-h != b+single+2*double:
                                        continue
                            raise AssertionError((name, loss, h, b, e, double, single))
    print("r", r, "gain", gain, "dimension", dimension, "integer cases", count)


def all_triples():
    """For the three moves, enumerate possible incidence patterns in one copy.

    Relabel the three distinct vertices visited at j as 0,1,2. Other vertices
    occurring on the three named edges need at most three further vertices.
    """
    patterns = set()
    for I, J, K in permutations(combinations(range(6), 2), 3):
        if 0 not in I or 1 not in I or 2 in I:
            continue
        if 0 not in J or 1 in J or 2 not in J:
            continue
        if 0 in K or 1 not in K or 2 not in K:
            continue
        patterns.add((I, J, K))
    assert patterns == {((0, 1), (0, 2), (1, 2))}
    print("Triangle forced by the local incidence pattern.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    all_triples()
    totals = [0, 0, 0]
    for name, q, edges, dimension, c in examples():
        print(name)
        triples, moves = edges_and_moves(q, edges)
        totals[0] += triples
        totals[1] += moves
        totals[2] += degree_checks(q, edges, c)
        power_upper(name, q, edges, dimension, c)
    for r, missing in [(15, {4, 8}), (16, {7}), (18, {5, 11})]:
        assert set(range(1, r))-previous(r) == missing
        print("Previous gaps", r, sorted(missing))
    print("Totals for triples, moves, subgraphs:", *totals)
    print("All checks passed.")

