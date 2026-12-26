"""Fit pure cycle spaces at prescribed contexts using saturated ternary-line packing."""
import argparse
import json
from itertools import combinations
from pathlib import Path
from pure_support import EVEN
from rank_budget import bound
from search_ds import Formula


def encode(shape, contexts, path):
    if set(shape) != {"T"}:
        raise ValueError("the line-space model uses only ternary residual inputs")
    hs = list(map(tuple, contexts))
    form = Formula()
    rows = {h: [form.var() for _ in range(9)] for h in hs}
    axes = range(len(shape))
    pure_basis = (0, 1, 3, 4)
    layer_costs = []
    for h, vs in rows.items():
        neighbors = [[rows[u] for u in hs if u[j] != h[j] and u[:j] + u[j + 1:] == h[:j] + h[j + 1:]] for j in axes]
        form.add(*vs)
        pivots = [form.var() for _ in pure_basis]
        layer_costs.extend(pivots)
        for mask in EVEN[1:]:
            lead = max(i for i, e in enumerate(pure_basis) if mask & (1 << e))
            form.add(*(-vs[e] for e in range(9) if mask & (1 << e)), pivots[lead])
        for e, v in enumerate(vs):
            x, y = divmod(e, 3)
            form.add(-v, *(vs[3 * a + y] for a in range(3) if a != x))
            form.add(-v, *(vs[3 * x + b] for b in range(3) if b != y))
            for j in axes:
                if h[j] < 2:
                    form.add(-v, *(n[e] for n in neighbors[j]))
            for js in combinations(axes, len(shape) - 2):
                form.add(-v, *(n[e] for j in js for n in neighbors[j]))
    bound(form, layer_costs, 4 * (1 + 2 * len(shape)))
    for j in axes:
        by_context = {}
        for h, vs in rows.items():
            by_context.setdefault(h[:j] + h[j + 1:], {})[h[j]] = vs
        # A nonzero even indicator is (x,y,x+y), where x,y are pure cycles.
        # Its restriction to the eight pure/private basis entries determines it.
        line_costs = []
        copies = {}
        for layers in by_context.values():
            if len(layers) < 2:
                continue
            flags = [form.var() for _ in range(8)]
            line_costs.extend(flags)
            for x in EVEN:
                for y in EVEN:
                    masks = (x, y, x ^ y)
                    if not (x or y) or any(m and i not in layers for i, m in enumerate(masks)):
                        continue
                    v = form.var()
                    copies.setdefault((x, y), []).append(v)
                    form.add(*(-layers[i][e] for i, mask in enumerate(masks) for e in range(9) if mask & (1 << e)), v)
                    lead = max(i * 4 + a for i, mask in enumerate((x, y)) for a, e in enumerate(pure_basis)
                               if mask & (1 << e))
                    form.add(-v, flags[lead])
        for values in copies.values():
            bound(form, values, 1)
        bound(form, line_costs, 8)
    for e in (0, 1, 3):
        form.add(rows[hs[0]][e])
    form.write(path)
    return form.variables, form.clauses


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("shape")
    p.add_argument("contexts", type=Path)
    p.add_argument("cnf")
    args = p.parse_args()
    print(encode(args.shape, json.loads(args.contexts.read_text()), args.cnf))
