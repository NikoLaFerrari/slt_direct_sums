"""Feasibility of pure-pair layers with all two-by-two projected cycle exclusions."""
from collections import defaultdict
from itertools import product, combinations
from pure_support import cycles, EVEN
from rank_budget import bound

def add_layers(f, selected, sizes, kinds, neighbor, case, status=None, large=None):
    axes = range(len(kinds))
    rows = {w: [f.var() for _ in range(9)] for w in selected}
    cost = []
    for w, vs in rows.items():
        f.add(-selected[w], *vs)
        flags = [f.var() for _ in range(4)]
        cost.extend(flags)
        for mask in EVEN[1:]:
            lead = max((i for i, e in enumerate((0, 1, 3, 4)) if mask >> e & 1))
            f.add(*(-vs[e] for e in range(9) if mask >> e & 1), flags[lead])
        for e, v in enumerate(vs):
            f.add(-v, selected[w])
            x, y = divmod(e, 3)
            f.add(-v, *(vs[3 * a + y] for a in range(3) if a != x))
            f.add(-v, *(vs[3 * x + b] for b in range(3) if b != y))
            for j in axes:
                if kinds[j] == 'T' and w[j] < 2:
                    f.add(-v, *(rows[u][e] for u in neighbor[w][j]))
            for js in combinations(axes, len(kinds) - 2):
                f.add(-v, *(rows[u][e] for j in js for u in neighbor[w][j]))
    bound(f, cost, 4 * (1 + sum((q - 1 for q in sizes))))
    # Normalize a row and its two pure neighbors at the same context
    # already chosen by the residual symmetry disjunction.
    t = kinds.count('T')
    if case is None or case < 0:
        anchors = []
        for m in range(1, t + 1):
            w = (0,) * m + (2,) * (t - m) + (0,) * (len(kinds) - t)
            a = f.var()
            anchors.append(a)
            for e in (0, 1, 3):
                f.add(-a, rows[w][e])
        f.add(*anchors)
    elif large:
        from ternary_lines import representative
        ctx = (0,) * case + (2,) * (t - 1 - case) + (0,) * (len(kinds) - t)
        for label, mask in enumerate(representative()):
            for e, v in enumerate(rows[(label,) + ctx]):
                f.add(v if mask >> e & 1 else -v)
    if large:
        # Exceptional triples cover K_{3,3} and share no cycle between
        # two levels. Seven edges or a K_{2,3} force two dimensions.
        for (j, c), (_, ex) in status.items():
            vs = [rows[c[:j] + (v,) + c[j:]] for v in range(3)]
            for col in zip(*vs):
                f.add(-ex, *col)
            for i, k in combinations(range(3), 2):
                for mask in EVEN[1:]:
                    f.add(-ex, *(-vs[level][e] for level in (i, k) for e in range(9) if mask >> e & 1))
        for w, vs in rows.items():
            for es in combinations(vs, 7):
                f.add(*(-v for v in es), large[w])
            for a, b in combinations(range(3), 2):
                for edges in ([vs[3*i+y] for i in (a, b) for y in range(3)],
                              [vs[3*x+i] for i in (a, b) for x in range(3)]):
                    f.add(*(-v for v in edges), large[w])
    for i, j in combinations(axes, 2):
        groups = defaultdict(list)
        for w, vs in rows.items():
            groups[w[i], w[j]].append(vs)
        seen = {}
        for p, items in groups.items():
            es = [f.var() for _ in range(9)]
            for vs in items:
                for v, s in zip(vs, es):
                    f.add(-v, s)
            seen[p] = es
        for mask in EVEN[1:]:
            marked = {}
            for p, vs in seen.items():
                hit = f.var()
                marked[p] = hit
                f.add(*(-vs[e] for e in range(9) if mask >> e & 1), hit)
            for cycle in cycles((sizes[i], sizes[j])):
                f.add(*(-marked[p] for p in cycle))
