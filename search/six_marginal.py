"""Six-input necessary conditions with four T inputs and two binary inputs.

A T input has alphabet 0,1,2. A row using 0 or 1 must move there.
Every selected row must move on at least five inputs in total.
"""
import argparse
from collections import defaultdict
from itertools import combinations, product

from pure_support import cycles
from rank_budget import bound
from search_ds import Formula, forbid_pseudocube, projection
from strengthen import ternary_prisms


def encode(shape, path, anchor):
    if shape != "TTTTBB" or anchor not in range(4):
        raise ValueError("use TTTTBB and an anchor between 0 and 3")
    sizes = (3, 3, 3, 3, 2, 2)
    axes = tuple(range(6))
    form = Formula()

    def box(keep):
        return product(*(range(sizes[i]) for i in keep))

    def near(u, j, n):
        return [u[:j] + (a,) + u[j+1:] for a in range(n) if a != u[j]]

    def mandatory(i, a):
        return shape[i] == 'T' and a < 2

    rows = {w: form.var() for w in box(axes)}

    def observe(keep):
        cells = defaultdict(list)
        for w, v in rows.items():
            cells[projection(w, keep)].append(v)
        seen = {u: form.var() for u in cells}
        for u, items in cells.items():
            for x in items:
                form.add(-x, seen[u])
            form.add(-seen[u], *items)
        return seen

    def add_moves(keep, seen):
        # The same condition holds in every projection and every
        # fixed complementary slice. A row can miss at most one axis.
        for u, v in seen.items():
            alts = [[seen[k] for k in near(u, j, sizes[i])] for j, i in enumerate(keep)]
            for j, i in enumerate(keep):
                if mandatory(i, u[j]):
                    form.add(-v, *alts[j])
            for j, k in combinations(range(len(keep)), 2):
                form.add(-v, *alts[j], *alts[k])

    for i, n in enumerate(sizes):
        for x in range(n):
            form.add(*(v for w, v in rows.items() if w[i] == x))
    add_moves(axes, rows)

    # A missing axis in a triple forces a three-dimensional pseudocube
    # on the omitted inputs. A unique destination in either other
    # direction would carry that same cube and make dimension four.
    for keep in combinations(axes, 3):
        seen = observe(keep)
        add_moves(keep, seen)
        for u, v in seen.items():
            neighbors = [[seen[k] for k in near(u, j, sizes[i])] for j, i in enumerate(keep)]
            for j, i in enumerate(keep):
                if mandatory(i, u[j]):
                    continue
                for k in range(3):
                    if k == j:
                        continue
                    for z in range(len(neighbors[k])):
                        form.add(-v, *neighbors[j], *neighbors[k][:z], *neighbors[k][z+1:])

    # The common trace of the two bit slices has dimension at most two.
    for i, kind in enumerate(shape):
        if kind != 'B':
            continue
        rest = tuple(j for j in axes if i != j)
        dup = {}
        for u in box(rest):
            dup[u] = form.var()
            form.add(*(-rows[u[:i] + (b,) + u[i:]] for b in range(2)), dup[u])
        limit = 1 + sum(sizes[j]-1 for j in rest)
        limit += sum((sizes[j]-1)*(sizes[k]-1) for j, k in combinations(rest, 2))
        bound(form, list(dup.values()), limit)
        for triple in combinations(rest, 3):
            pts = {u: form.var() for u in box(triple)}
            ids = [rest.index(i) for i in triple]
            for u, v in dup.items():
                form.add(-v, pts[projection(u, ids)])
            for pattern in ternary_prisms(tuple(sizes[j] for j in triple)):
                form.add(*(-pts[u] for u in pattern))

    for keep in combinations(axes, 4):
        seen = observe(keep)
        add_moves(keep, seen)
        drop = tuple(i for i in axes if i not in keep)
        # Exact projection peeling on the only four-ternary projection.
        # With a bit, it suffices to check the common triple projection.
        no_bit = all(sizes[j] != 2 for j in keep)
        if no_bit:
            forbid_pseudocube(form, seen, False)
        for a, i in enumerate(keep):
            if sizes[i] != 2 and not no_bit:
                continue
            rest = keep[:a] + keep[a+1:]
            for x, y in combinations(range(sizes[i]), 2):
                common = {u: form.var() for u in box(rest)}
                for u, z in common.items():
                    form.add(-seen[u[:a] + (x,) + u[a:]], -seen[u[:a] + (y,) + u[a:]], z)
                for pat in ternary_prisms(tuple(sizes[k] for k in rest)):
                    form.add(*(-common[u] for u in pat))

        # In a nonempty peelable four-projection some row is deficient.
        deficient = {}
        reason = []
        for u, v in seen.items():
            d = form.var()
            deficient[u] = d
            form.add(-d, v)
            admit = []
            for j, i in enumerate(keep):
                if mandatory(i, u[j]):
                    continue
                alts = [seen[t] for t in near(u, j, sizes[i])]
                r = form.var()
                admit.append(r)
                form.add(-v, *alts, r)
                form.add(-r, d)
                for x in alts:
                    form.add(-r, -x)
                if no_bit and sum(c < 2 for c in u) > anchor:
                    form.add(-r)
            form.add(-d, *admit)
            reason.append(d)
            # Every lift of a deficient cell moves on both omitted axes.
            for x in box(drop):
                w = tuple(u[keep.index(i)] if i in keep else x[drop.index(i)] for i in axes)
                for i in drop:
                    form.add(-d, -rows[w], *(rows[u2] for u2 in near(w, i, sizes[i])))
        form.add(*reason)
        if no_bit:
            # Choose a deficient row maximizing its number of private
            # labels. Normalize it by permuting the four T axes and
            # exchanging their private labels. All four bit lifts occur.
            u = (2,) + (0,)*anchor + (2,)*(3-anchor)
            form.add(seen[u])
            form.add(-seen[(0,) + u[1:]])
            form.add(-seen[(1,) + u[1:]])
            form.add(rows[u + (0, 0)])

        # Each marked context contains a cycle on the omitted pair.
        # A compulsory move with a unique destination copies that cycle.
        cap = (sizes[drop[0]]-1)*(sizes[drop[1]]-1)
        marked = {}
        for u, d in deficient.items():
            t = form.var()
            marked[u] = t
            form.add(-d, t)
            form.add(-t, seen[u])
        for u, t in marked.items():
            for j, i in enumerate(keep):
                alts = near(u, j, sizes[i])
                for k in alts:
                    must = [] if mandatory(i, u[j]) else [-deficient[u]]
                    form.add(-t, *must, -seen[k], *(seen[v] for v in alts if v != k), marked[k])
        bound(form, list(marked.values()), cap*(1 + sum(sizes[i]-1 for i in keep)))
        if cap == 1:
            # All cycles on the two bits are the very same square.
            for a, b in combinations(range(4), 2):
                cells = {u: form.var() for u in box((keep[a], keep[b]))}
                for w, v in marked.items():
                    form.add(-v, cells[w[a], w[b]])
                for c in cycles((sizes[keep[a]], sizes[keep[b]])):
                    form.add(*(-cells[k] for k in c))
        else:
            for i in keep:
                if sizes[i] != 2:
                    continue
                a = keep.index(i)
                shared = []
                for u in box(keep[:a] + keep[a+1:]):
                    t = form.var()
                    shared.append(t)
                    # A copy is forced only when the other bit level is present.
                    form.add(-seen[u[:a] + (1,) + u[a:]], -deficient[u[:a] + (0,) + u[a:]], t)
                    form.add(-seen[u[:a] + (0,) + u[a:]], -deficient[u[:a] + (1,) + u[a:]], t)
                bound(form, shared, cap)

        # A projected pair whose deletion kills u must see every word
        # in the omitted pair over u. For deficient u these forced pairs
        # therefore cannot contain a cycle.
        for a, b in combinations(range(4), 2):
            survivor = {}
            for x in box((keep[a], keep[b])):
                lookup = {w: form.var() for w in seen if (w[a], w[b]) != x}
                for w, z in lookup.items():
                    form.add(-z, seen[w])
                for w, z in lookup.items():
                    alts = [[lookup[k] for k in near(w, j, sizes[i]) if k in lookup]
                            for j, i in enumerate(keep)]
                    for j, i in enumerate(keep):
                        if mandatory(i, w[j]):
                            form.add(-z, *alts[j])
                    for j, k in combinations(range(4), 2):
                        form.add(-z, *alts[j], *alts[k])
                survivor[x] = lookup
            for c in cycles((sizes[keep[a]], sizes[keep[b]])):
                for u, d in deficient.items():
                    form.add(-d, *(survivor[x][u] for x in c if u in survivor[x]))
    form.write(path)
    return form.variables, form.clauses


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchor", type=int, choices=range(4))
    parser.add_argument("cnf")
    args = parser.parse_args()
    print(encode("TTTTBB", args.cnf, args.anchor))
