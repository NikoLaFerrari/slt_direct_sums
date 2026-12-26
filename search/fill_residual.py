"""Check an exact marginal filling of a prescribed residual support."""
from collections import defaultdict
from itertools import product, combinations
from search_ds import Formula, forbid_pseudocube
from pure_support import cycles, EVEN
from strengthen import ternary_prisms
from rank_budget import bound

def add_rank_three(form, shape, rows):
    """Exclude rank four in every projection of a binary/ternary trace."""
    for axes in combinations(range(len(shape)), 4):
        binary = tuple((i for i in axes if shape[i] == 2))[:2]
        rest = tuple((i for i in axes if i not in binary))
        cells = defaultdict(list)
        for word, v in rows:
            cells[tuple((word[i] for i in (*rest, *binary)))].append(v)
        seen = {}
        for key, sources in cells.items():
            n = form.var()
            seen[key] = n
            for v in sources:
                form.add(-v, n)
        if not binary:
            forbid_pseudocube(form, seen, False)
            continue
        common = {}
        for ctx in product(*(range(shape[i]) for i in rest)):
            keys = [(*ctx, *z) for z in product(range(2), repeat=len(binary))]
            if all((key in seen for key in keys)):
                v = form.var()
                common[ctx] = v
                form.add(*(-seen[key] for key in keys), v)
        obstructions = cycles(tuple((shape[i] for i in rest))) if len(binary) == 2 else ternary_prisms((3, 3, 3))
        for pattern in obstructions:
            if all((pt in common for pt in pattern)):
                form.add(*(-common[pt] for pt in pattern))


def encode(kinds, contexts, path):
    contexts = [tuple(w) for w in contexts]
    sizes = tuple((3 if k == 'T' else 2 for k in kinds))
    form = Formula()
    member = {w: [form.var() for _ in range(9)] for w in contexts}
    for x in range(3):
        for line in ([3 * x + y for y in range(3)], [3 * y + x for y in range(3)]):
            form.add(*(vs[e] for vs in member.values() for e in line))
    cost = []
    for w, vs in member.items():
        form.add(*vs)
        pivots = [form.var() for _ in range(4)]
        cost += pivots
        for mask in EVEN[1:]:
            lead = max((i for i, e in enumerate((0, 1, 3, 4)) if mask >> e & 1))
            form.add(*(-vs[e] for e in range(9) if mask >> e & 1), pivots[lead])
        for e, v in enumerate(vs):
            x, y = divmod(e, 3)
            form.add(-v, *(vs[3 * a + y] for a in range(3) if a != x))
            form.add(-v, *(vs[3 * x + b] for b in range(3) if b != y))
            moves = []
            for j, n in enumerate(sizes):
                other = [w[:j] + (a,) + w[j + 1:] for a in range(n) if a != w[j]]
                moves.append([member[u][e] for u in other if u in member])
                if kinds[j] == 'T' and w[j] < 2:
                    form.add(-v, *moves[-1])
            for js in combinations(range(len(kinds)), len(kinds) - 2):
                form.add(-v, *(m for j in js for m in moves[j]))
    bound(form, cost, 4 * (1 + sum((n - 1 for n in sizes))))
    shape = (3, 3, *sizes)
    rows = [((e // 3, e % 3, *w), v) for w, vs in member.items() for e, v in enumerate(vs)]
    add_rank_three(form, shape, rows)
    for e in (0, 1, 3):
        form.add(member[contexts[0]][e])
    form.write(path)
    return (form.variables, form.clauses)
if __name__ == '__main__':
    import argparse, json
    from pathlib import Path
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('shape')
    p.add_argument('contexts', type=Path)
    p.add_argument('cnf')
    args = p.parse_args()
    print(encode(args.shape, json.loads(args.contexts.read_text()), args.cnf))
