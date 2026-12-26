"""One injective ternary input and six residual T/B inputs in an eight-input marginal."""
import argparse
from itertools import combinations, product
from pathlib import Path
from fill_residual import add_rank_three
from rank_budget import bound
from search_ds import Formula


def encode(shape, path):
    t = shape.count("T")
    if len(shape) != 6 or shape != "T" * t + "B" * (6 - t) or t < 2:
        raise ValueError("use six T/B inputs with at least two T inputs, in T-first order")
    sizes = tuple(3 if k == "T" else 2 for k in shape)
    axes = range(6)
    contexts = list(product(*(range(n) for n in sizes)))
    form = Formula()
    rows = {h: [form.var() for _ in range(3)] for h in contexts}
    for typ, n in enumerate((3, *sizes)):
        for a in range(n):
            form.add(*(v for h, vs in rows.items() for e, v in enumerate(vs) if (e, *h)[typ] == a))
    for h, vs in rows.items():
        for label, v in enumerate(vs):
            form.add(-v, *(x for i, x in enumerate(vs) if i != label))
            neighbors = [[rows[h[:j] + (a,) + h[j + 1:]][label] for a in range(n) if a != h[j]]
                         for j, n in enumerate(sizes)]
            for j in range(t):
                if h[j] < 2:
                    form.add(-v, *neighbors[j])
            for unavailable in combinations(axes, 3):
                form.add(-v, *(x for j in unavailable for x in neighbors[j]))
    # Normalize a context with the maximum number of private T labels.
    anchors = []
    for k in range(1, t + 1):
        h = (0,) * k + (2,) * (t - k) + (0,) * (6 - t)
        anchor = form.var()
        anchors.append(anchor)
        form.add(-anchor, rows[h][0])
        form.add(-anchor, rows[h][1])
        for u, vs in rows.items():
            if sum(a < 2 for a in u[:t]) > k:
                for v in vs:
                    form.add(-anchor, -v)
    form.add(*anchors)

    # Over a fixed rectangle on two residual axes, copies of a pure pair at
    # all four corners give even indicators on three inputs. All such
    # indicators lie in a two-dimensional space for the fixed rectangle.
    pairs = list(combinations(range(3), 2))
    for i, j in combinations(axes, 2):
        groups = {}
        for h, vs in rows.items():
            context = tuple(h[d] for d in axes if d not in (i, j))
            groups.setdefault(context, {})[h[i], h[j]] = vs
        for pi, pj in product(combinations(range(sizes[i]), 2), combinations(range(sizes[j]), 2)):
            charges = []
            copies = {pair: [] for pair in pairs}
            for cells in groups.values():
                present = form.var()
                charges.append(present)
                for pair in pairs:
                    copy = form.var()
                    copies[pair].append(copy)
                    form.add(*(-cells[xy][e] for xy in product(pi, pj) for e in pair), copy)
                    form.add(-copy, present)
            bound(form, charges, 2)
            for indicators in copies.values():
                bound(form, indicators, 1)
    entries = [((e, *h), v) for h, vs in rows.items() for e, v in enumerate(vs)]
    add_rank_three(form, (3, *sizes), entries)
    form.write(path)
    return form.variables, form.clauses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape")
    parser.add_argument("cnf", type=Path)
    args = parser.parse_args()
    print(encode(args.shape, args.cnf))
