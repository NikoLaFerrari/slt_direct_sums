"""Small integer checks in the proof for eight disjoint doubled pairs.

No SAT solver or external Python package is required. The table for the
triangle bound uses a recurrence on the number of edges. The second check
retains separate parameters for the two factors and tests both orders.
"""
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def edges(vertices, parts):
    """Edges of the balanced complete multipartite graph."""
    q, remainder = divmod(vertices, parts)
    return (comb(vertices, 2) - remainder * comb(q + 1, 2)
            - (parts - remainder) * comb(q, 2))


def triangle_limits():
    values = [0]
    for b in range(1, 113):
        n = next(n for n in range(2, 17) if edges(n, 8) >= b)
        values.append(max(values[b-d] + edges(d, 7)
                          for d in range(1, 2*b//n + 1)))
    return values


def verify_triple_graph():
    """Verify the action of the adjacency matrix on all incidence vectors."""
    triples = [frozenset(s) for s in combinations(range(8), 3)]
    for s in triples:
        adjacent = [t for t in triples if len(t & s) == 2]
        assert len(adjacent) == 15
        for r in range(4):
            for subset in combinations(range(8), r):
                a = frozenset(subset)
                lhs = sum(a <= t for t in adjacent)
                rhs = (15-9*r+r*r) * (a <= s)
                rhs += (4-r) * sum((a-{v}) <= s for v in a)
                assert lhs == rhs


def weighted(m):
    """Three times the integer upper bound for the lift incidences."""
    return 5*((49*m + m*m)//14)


def main():
    verify_triple_graph()
    for t in range(5):
        for n in range(17):
            assert 3*t*n <= 6*n + 6*max(0, n-5) + 5*comb(t, 2)
    limits = triangle_limits()
    table = []
    for m in range(1, 57):
        costs = {}
        for b, triangles in enumerate(limits):
            critical = 70 + 2*b
            rows = 17 + b + triangles
            if rows < critical + 14*m:
                continue
            if critical > min(252+2*m, 56+15*m):
                continue
            n4 = rows - critical - 8*m
            excess = 252 + 2*m - critical
            upper = 6*n4 + 6*excess + weighted(m)
            assert upper < 72*m
            costs[b] = 72*m - upper
        if costs:
            line = (m, min(costs), max(costs), min(costs.values()))
            print(*line)
            table.append(line)
    assert table == [(14, 96, 98, 3), (15, 98, 105, 74),
                     (16, 105, 107, 110), (17, 107, 108, 152),
                     (18, 109, 109, 188)]

    # Cross-check without picking the side with more triples. Compute the
    # edge bound directly from the possible numbers of nonisolated vertices.
    other = [0]
    for b in range(1, 113):
        other.append(max(other[b-d]+edges(d, 7)
                         for n in range(2, 17) if edges(n, 8) >= b
                         for d in range(1, 2*b//n + 1)))
    assert other == limits
    feasible = set()
    for m in range(1, 57):
        for k in range(1, 57):
            for b, triangles in enumerate(other):
                c = 70 + 2*b
                n4 = 17+b+triangles - c - 8*m
                slack = 252+6*k-4*m-c
                if slack < 0 or c + m - 16*k > 56 or n4 < 6*m:
                    continue
                if 72*m <= 6*(n4+slack) + weighted(m):
                    feasible.add((m, k))
    assert not any((k, m) in feasible for m, k in feasible)
    print("Verified the recurrence, the incidence calculation and both marginal bounds.")


if __name__ == "__main__":
    main()
