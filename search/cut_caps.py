"""Count forced copies of pure cycles across a pair of labels on a residual axis."""
from itertools import combinations, product
from rank_budget import bound

def add_cut_caps(f, selected, sizes, kinds, neighbor, status=None, large=None):
    axes = range(len(kinds))
    # If exactly three residual directions are available at w, every word
    # at w needs all three. Each absent axis contributes one possible reason.
    tight = {}
    for w in selected:
        v = f.var()
        tight[w] = v
        for absent in combinations(axes, len(kinds) - 3):
            f.add(-selected[w], *(selected[k] for j in absent for k in neighbor[w][j]), v)
    for j, q in enumerate(sizes):
        groups = {pair: [] for pair in combinations(range(q), 2)}
        ordinary = []
        for ctx in product(*(range(n) for i, n in enumerate(sizes) if i != j)):
            words = [ctx[:j] + (a,) + ctx[j:] for a in range(q)]
            good, exc = status[j, ctx] if status is not None and q == 3 else (f.var(), None)
            ordinary.append(good)
            hits_here = []
            for pair, hits in groups.items():
                a, b = pair
                hit = f.var()
                hits.append(hit)
                hits_here.append(hit)
                if status is not None and q == 3:
                    f.add(-hit, -exc)
                f.add(-hit, good)
                # With only two occupied levels a forced copy of a
                # two-cycle space consumes one additional dimension.
                if large:
                    dual = f.var()
                    hits.append(dual)
                    ordinary.append(dual)
                for src, dst in ((a, b), (b, a)):
                    w = words[src]
                    alternatives = [selected[u] for k, u in enumerate(words) if k not in pair]
                    # If the row must move here and there is no third option,
                    # its pure cycle is shared across this particular cut.
                    mandatory = selected[w] if q == 3 and src < 2 else tight[w]
                    f.add(-mandatory, -selected[words[dst]], *alternatives, hit)
                    if large:
                        f.add(-mandatory, -large[w], -selected[words[dst]], *alternatives, dual)
                        f.add(-mandatory, -large[w], -selected[words[dst]], *alternatives, large[words[dst]])
            if status is not None and q == 3:
                second = f.var()
                for a, b in combinations(hits_here, 2):
                    f.add(-a, -b, second)
                ordinary.append(second)
        for hits in groups.values():
            bound(f, hits, 4)
        bound(f, ordinary, 4 * (q - 1))
