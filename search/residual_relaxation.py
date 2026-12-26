"""Existence of a residual support after all projected pair-deletion tests."""
from collections import defaultdict
from itertools import product, combinations
from search_ds import Formula
from pure_support import cycles
from rank_budget import bound

def encode(kinds, path, project_cost=False, pure_layers=False, cut_caps=False, case=None, residual_rank=False, double_cycles=False):
    t_count = kinds.count('T')
    if len(kinds) not in (5, 6) or not t_count or kinds != 'T' * t_count + 'B' * kinds.count('B'):
        raise ValueError("use five or six residual inputs, with all T inputs before the B inputs")
    if double_cycles and (case is None or not project_cost):
        raise ValueError("the double-cycle option needs a case, projected costs and cut caps")
    if case is not None and (not cut_caps or case not in range(-1, t_count)):
        raise ValueError("use -1 or a possible number of private labels")
    sizes = tuple((3 if k == 'T' else 2 for k in kinds))
    words = list(product(*(range(n) for n in sizes)))
    form = Formula()
    selected = {w: form.var() for w in words}
    axes = range(len(kinds))
    neighbor = {w: [[w[:j] + (v,) + w[j + 1:] for v in range(n) if v != w[j]] for j, n in enumerate(sizes)] for w in words}

    def moves(lookup):
        for w, var in lookup.items():
            alternatives = [[lookup[v] for v in line if v in lookup] for line in neighbor[w]]
            for j in axes:
                if kinds[j] == 'T' and w[j] < 2:
                    form.add(-var, *alternatives[j])
            for unavailable in combinations(axes, len(kinds) - 3 + 1):
                form.add(-var, *(v for j in unavailable for v in alternatives[j]))
    moves(selected)
    for j, n in enumerate(sizes):
        for a in range(n):
            form.add(*(v for w, v in selected.items() if w[j] == a))
    cap = 4 * (1 + sum((n - 1 for n in sizes)))
    bound(form, list(selected.values()), cap)
    # Normalize one row by bit flips, permutations of the T axes, and
    # exchanges of the two private labels within each T axis.
    t = kinds.count('T')
    b = kinds.count('B')
    if case is None or case < 0:
        form.add(*(selected[(0,) * r + (2,) * (t - r) + (0,) * b] for r in range(1, t + 1)))
    # In a genuine filling, large[w] means that the graph at w has
    # cycle dimension at least two. The implications below only recognize
    # some ways of forcing it, which suffices for a necessary test.
    large = {}
    if double_cycles:
        large = {w: form.var() for w in words}
        for w in words:
            form.add(-large[w], selected[w])
        bound(form, list(selected.values()) + list(large.values()), cap)
    rich_at = {}
    exceptional_lines = []
    status = {}
    for j in range(t):
        private = []
        good = []
        bad = []
        other = list(product(*(range(n) for i, n in enumerate(sizes) if i != j)))
        for c in other:
            line = [c[:j] + (a,) + c[j:] for a in range(3)]
            p, g, e = (form.var() for _ in range(3))
            private.append(p)
            good.append(g)
            bad.append(e)
            exceptional_lines.append((j, line[2], e))
            status[j, c] = (g, e)
            for w in line[:2]:
                form.add(-selected[w], p)
            form.add(-p, g, e)
            for w in line:
                form.add(-e, selected[w])
            if double_cycles:
                form.add(-e, large[line[0]], large[line[1]])
                form.add(-e, -large[line[2]])
                form.add(-e, -large[line[0]], -large[line[1]])
            # A central-only pure edge cannot move along j. Its context in
            # this central slice needs moves in at least three remaining axes.
            alternatives = [[selected[v] for v in neighbor[line[2]][i]] for i in axes if i != j]
            for js in combinations(range(len(alternatives)), len(alternatives) - 3 + 1):
                form.add(-e, *(v for i in js for v in alternatives[i]))
        bound(form, private, (cap + 16) // 4)
        bound(form, good, 8)
        bound(form, list(selected.values()) + bad, cap)
    if project_cost:
        # Projecting away any set of residual axes preserves the two-axis
        # budget. An exceptional line along a deleted axis fills all nine
        # pure pairs and costs four at the projected context containing it.
        for size in range(1, len(kinds)):
            for keep in combinations(axes, size):
                cells = defaultdict(list)
                heavy = defaultdict(list)
                for w, v in selected.items():
                    cells[tuple((w[i] for i in keep))].append(v)
                for j, w, v in exceptional_lines:
                    if j not in keep:
                        heavy[tuple((w[i] for i in keep))].append(v)
                charges = []
                excess = defaultdict(list)
                for w, v in large.items():
                    excess[tuple(w[i] for i in keep)].append(v)
                for key, members in cells.items():
                    used = form.var()
                    for v in members:
                        form.add(-v, used)
                    charges.append(used)
                    if double_cycles:
                        second = form.var()
                        for x in excess[key]:
                            form.add(-x, second)
                        charges.append(second)
                    if key in heavy:
                        rich = form.var()
                        for v in heavy[key]:
                            form.add(-v, rich)
                        if double_cycles:
                            form.add(-rich, second)
                            charges.extend([rich] * 2)
                            if size == 2:
                                rich_at[keep, key] = rich
                        else:
                            charges.extend([rich] * 3)
                bound(form, charges, 4 * (1 + sum((sizes[i] - 1 for i in keep))))
    for i, j in combinations(axes, 2):
        survivor = {}
        for p in product(range(sizes[i]), range(sizes[j])):
            lookup = {w: form.var() for w in words if (w[i], w[j]) != p}
            for w, v in lookup.items():
                form.add(-v, selected[w])
            # A rich cell already contains every pure edge. It cannot
            # serve as the omitted pair that breaks a projected cycle.
            if ((i, j), p) in rich_at:
                for v in lookup.values():
                    form.add(-v, -rich_at[(i, j), p])
            moves(lookup)
            survivor[p] = lookup
        for c in cycles((sizes[i], sizes[j])):
            for w, v in selected.items():
                form.add(-v, *(survivor[p][w] for p in c if w in survivor[p]))
    if pure_layers:
        from pure_projection import add_layers
        add_layers(form, selected, sizes, kinds, neighbor, case, status, large)
    if residual_rank:
        from residual_rank import add_residual_rank
        add_residual_rank(form, selected, sizes)
    if cut_caps:
        from cut_caps import add_cut_caps
        if case is None:
            add_cut_caps(form, selected, sizes, kinds, neighbor)
        else:
            add_cut_caps(form, selected, sizes, kinds, neighbor, status, large)
            if case < 0:
                for _, _, e in exceptional_lines:
                    form.add(-e)
            else:
                ctx = (0,) * case + (2,) * (t_count - 1 - case) + (0,) * b
                form.add(status[0, ctx][1])
                # Choose an exceptional line with as many private labels as
                # possible in its complementary context.
                for (j, u), (g, e) in status.items():
                    if sum((x < 2 for x in u[:t_count - 1])) > case:
                        form.add(-e)
    form.write(path)
    return (form.variables, form.clauses)

if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('shape', help='five or six T/B inputs, with T inputs first')
    parser.add_argument('cnf')
    parser.add_argument('--project-cost', action='store_true')
    parser.add_argument('--pure-layers', action='store_true')
    parser.add_argument('--cut-caps', action='store_true')
    parser.add_argument('--residual-rank', action='store_true')
    parser.add_argument('--exception-case', type=int, choices=range(-1, 6))
    parser.add_argument('--double-cycles', action='store_true',
                        help='propagate the cost of a second cycle and all nine-edge projected cells')
    args = parser.parse_args()
    if args.exception_case is not None and not args.cut_caps:
        parser.error('--exception-case requires --cut-caps')
    print(encode(args.shape, args.cnf, args.project_cost, args.pure_layers, args.cut_caps, args.exception_case, args.residual_rank, args.double_cycles))
