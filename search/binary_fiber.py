"""Choose three-input pure slices over an enumerated four- or five-bit support."""
from collections import defaultdict
from itertools import product, combinations
from pathlib import Path
from search_ds import Formula, forbid_pseudocube
from pure_support import cycles, EVEN
from rank_budget import bound
from binary_supports import bits

def encode(support, path, binary_axes=4, exceptional_anchor=False):
    vertices = list(bits(support))
    words = list(product(range(3), range(3), range(4)))
    f = Formula()
    row = {(h, w): f.var() for h in vertices for w in words}
    for h in vertices:
        f.add(*(row[h, w] for w in words))
    for j, q in enumerate((3, 3, 4)):
        for v in range(q):
            f.add(*(x for (h, w), x in row.items() if w[j] == v))
    for (h, w), v in row.items():
        for j, q in enumerate((3, 3, 4)):
            f.add(-v, *(row[h, w[:j] + (t,) + w[j + 1:]] for t in range(q) if t != w[j]))
        neighbors = [row[k, w] for j in range(binary_axes) if (k := (h ^ 1 << j)) in vertices]
        for i in range(len(neighbors)):
            f.add(-v, *neighbors[:i], *neighbors[i + 1:])
    # Pure cycle cost across the four Q layers, then across all bit contexts.
    charges = []
    for h, q in product(vertices, range(4)):
        flags = [f.var() for _ in range(4)]
        charges.extend(flags)
        for mask in EVEN[1:]:
            lead = max((i for i, e in enumerate((0, 1, 3, 4)) if mask >> e & 1))
            f.add(*(-row[h, (e // 3, e % 3, q)] for e in range(9) if mask >> e & 1), flags[lead])
    bound(f, charges, 4 * (4 + binary_axes))
    # A realized binary direction at a pure word means that this word occurs
    # at both bit values, even when the other coordinates differ.
    for j in range(binary_axes):
        shared = {}
        at = {}
        for w in words:
            for a in range(2):
                v = f.var()
                at[w, a] = v
                choices = [row[h, w] for h in vertices if h >> j & 1 == a]
                for x in choices:
                    f.add(-x, v)
                f.add(-v, *choices)
            shared[w] = f.var()
            f.add(-at[w, 0], -at[w, 1], shared[w])
        forbid_pseudocube(f, shared, False)
        for h in vertices:
            private = []
            for w in words:
                v = f.var()
                private.append(v)
                f.add(-v, row[h, w])
                f.add(-v, -at[w, 1 - (h >> j & 1)])
            f.add(*private)
    # All other four-position sets have two or more binary positions. Use
    # the first two as a binary square and forbid every projected residual cycle.
    allrows = [((*w, *(h >> j & 1 for j in range(binary_axes))), v) for (h, w), v in row.items()]
    shape = (3, 3, 4) + (2,) * binary_axes
    for axes in combinations(range(len(shape)), 4):
        binary = tuple((i for i in axes if i >= 3))
        if len(binary) < 2:
            continue
        sq = binary[:2]
        pair = tuple((i for i in axes if i not in sq))
        cells = defaultdict(list)
        for w, v in allrows:
            cells[tuple((w[i] for i in (*pair, *sq)))].append(v)
        proj = {}
        for k, vs in cells.items():
            n = f.var()
            proj[k] = n
            for v in vs:
                f.add(-v, n)
        common = {}
        for a, b in product(range(shape[pair[0]]), range(shape[pair[1]])):
            keys = [(a, b, *xy) for xy in product(range(2), repeat=2)]
            if all((k in proj for k in keys)):
                v = f.var()
                common[a, b] = v
                f.add(*(-proj[k] for k in keys), v)
        for cycle in cycles(tuple((shape[i] for i in pair))):
            if all((e in common for e in cycle)):
                f.add(*(-common[e] for e in cycle))
    # A row and one neighbor on each of its three pure axes can be normalized
    # independently by the three label permutations, at the same chosen corner.
    if exceptional_anchor:
        from quaternary import exceptional_patterns, CANONICAL
        if len(vertices) <= 12:
            raise ValueError('the exceptional normalization requires more than twelve slices')
        canonical = []
        ordinary = []
        tight = 2 * len(vertices) + 2 * (len(vertices) - 12) == 4 * (4 + binary_axes)
        for h in vertices:
            normal = f.var()
            ordinary.append(normal)
            options = []
            for pattern in exceptional_patterns():
                pick = f.var()
                options.append(pick)
                if pattern == CANONICAL:
                    canonical.append(pick)
                for w in words:
                    v = row[h, w]
                    f.add(-pick, v if pattern[w[2]] >> 3 * w[0] + w[1] & 1 else -v)
            f.add(normal, *options)
            if tight:
                prisms = []
                for cycle, qs in product(EVEN[1:], combinations(range(4), 2)):
                    pick = f.var()
                    prisms.append(pick)
                    for w in words:
                        v = row[h, w]
                        f.add(-pick, v if w[2] in qs and cycle >> 3 * w[0] + w[1] & 1 else -v)
                f.add(-normal, *prisms)
        bound(f, ordinary, 12)
        f.add(*canonical)
    else:
        h = vertices[0]
        for w in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
            f.add(row[h, w])
    f.write(path)
    return (f.variables, f.clauses)
if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('support', type=int)
    parser.add_argument('cnf', type=Path)
    parser.add_argument('--binary-axes', type=int, choices=(4, 5), default=4)
    parser.add_argument('--exceptional-anchor', action='store_true')
    args = parser.parse_args()
    print(encode(args.support, args.cnf, args.binary_axes, args.exceptional_anchor))
