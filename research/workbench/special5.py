"""Finite tests for three tags, including two ternary tags with private labels.

The local formula fixes one value of the first tag and its union of binary
words. The extension formula fixes the union at the first value of that
tag, leaving its other values unrestricted. See five_bit_planes.cpp for
the reduction to these supports and the final simultaneous-support test.
"""
import argparse
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

from pure_support import cycles
from rank_budget import bound
from search_ds import Formula, forbid_pseudocube, projection
from strengthen import ternary_prisms

BASE = Path(__file__).resolve().parent
EXTENSIONS = (996223, 18852799)
LAST = 16383
BITS = tuple(range(5))
GROUPS = {k: tuple(combinations(BITS, k)) for k in range(1, 5)}


def words(mask):
    return [w for w in range(32) if mask >> w & 1]


def tasks(planes):
    with planes.open() as stream:
        cases = [tuple(map(int, row.split())) for row in stream]
    if len(cases) != 777 or len(set(cases)) != 777:
        raise ValueError("need the 777 lines emitted by five_bit_planes")
    assert (3, LAST) in cases and all((2, m) in cases for m in EXTENSIONS)
    local = [(0, m) for _, m in cases if m not in (*EXTENSIONS, LAST)]
    return local + list(product((3, 4, 5), EXTENSIONS))


def bit_core(support):
    s = set(support)
    while True:
        t = {w for w in s if sum((w ^ (1 << j)) in s for j in BITS) >= 2}
        if t == s:
            return t
        s = t


def lex_max(form, pairs, depth=None):
    """The membership vector dominates its image in lexicographic order."""
    prefix = []
    for x, y in pairs:
        if x == y:
            continue
        form.add(*prefix, x, -y)
        if depth is not None:
            depth -= 1
            if depth <= 0:
                return
        eq = form.var()
        form.add(*prefix, -x, -y, eq)
        form.add(*prefix, x, y, eq)
        prefix = [-eq]


def encode(q, mask, path, kinds="TT", symmetry=True, peel=True, quota=2, first_pure=False, constraints=(), special=None):
    """q=0 for one plane, q>=3 for an extension with q first-tag values."""
    full = q != 0
    sizes = ((q,) if full else ()) + tuple(4 if x in "QU" else 3 for x in kinds)
    axes = tuple(range(len(sizes)))
    form = Formula()
    support = words(mask)
    domain = list(range(32)) if full else support
    letters = list(product(*(range(k) for k in sizes)))
    rows = {(h, w): form.var() for h in letters for w in domain}

    @lru_cache(None)
    def tuples(ids):
        return list(product(*(range(sizes[i]) for i in ids)))

    def some(ls):
        if len(ls) == 1:
            return ls[0]
        v = form.var()
        for x in ls:
            form.add(-x, v)
        form.add(-v, *ls)
        return v

    def every(ls):
        if len(ls) == 1:
            return ls[0]
        v = form.var()
        form.add(*(-x for x in ls), v)
        for x in ls:
            form.add(x, -v)
        return v

    @lru_cache(None)
    def union(ids, labels):
        group = [h for h in letters if projection(h, ids) == labels]
        return {w: some([rows[h, w] for h in group]) for w in domain}

    @lru_cache(None)
    def shattered(ids, labels, group):
        key = sum(1 << j for j in group)
        cells = union(ids, labels)
        flags = []
        for pattern in range(32):
            if pattern & ~key:
                continue
            block = [w for w in domain if w & key == pattern]
            y = some([cells[w] for w in block])
            if peel and not full:
                # The union has minimum binary degree two. Missing a
                # pattern also excludes every word outside the 2-core.
                core = bit_core(w for w in domain if w & key != pattern)
                for w in domain:
                    if w not in core and w not in block:
                        form.add(-cells[w], y)
            flags.append(y)
        return every(flags)

    def at_least(v, ls, count):
        for z in combinations(ls, max(0, len(ls) - count + 1)):
            form.add(-v, *z)

    # In a local plane the omitted tag accounts for at most one move.
    # Tags T require moves at 0 and 1, and P and Q require all moves.
    labels = (("Q" if first_pure else "A") if full else "") + kinds
    for h in letters:
        for w in domain:
            v = rows[h, w]
            bits = [rows[h, w ^ (1 << i)] for i in BITS if (h, w ^ (1 << i)) in rows]
            at_least(v, bits, 2)
            tag_moves = []
            for j in axes:
                opts = [rows[h[:j] + (x,) + h[j+1:], w]
                        for x in range(sizes[j]) if x != h[j]]
                change = some(opts)
                if labels[j] in "PQ" or (labels[j] == "T" and h[j] < 2):
                    form.add(-v, change)
                tag_moves.append(change)
            at_least(v, tag_moves + bits, len(axes) + 2)

    # A triple of bits has at most one owner on each individual tag.
    for i in axes:
        if full:
            for x in range(sizes[i]):
                form.add(*union((i,), (x,)).values())
        for t in GROUPS[3]:
            flags = [shattered((i,), (x,), t) for x in range(sizes[i])]
            for v, w in combinations(flags, 2):
                form.add(-v, -w)

    # For any two tags, the cells shattering the same bit pair form a forest.
    for ids in combinations(axes, 2):
        boxes = cycles([sizes[j] for j in ids])
        for pair in GROUPS[2]:
            flags = {h: shattered(ids, h, pair) for h in tuples(ids)}
            for box in boxes:
                form.add(*(-flags[h] for h in box))
            if full:
                for h, x in flags.items():
                    for i, a in zip(ids, h):
                        form.add(-x, shattered((i,), (a,), pair))

    if full:
        # The tuples at which one bit takes both values contain no tag
        # pseudocube. For a 3x3x3 box it suffices to forbid even subsets
        # as a necessary condition. Larger boxes use exact peeling.
        for singleton in GROUPS[1]:
            flags = {h: shattered(axes, h, singleton) for h in letters}
            if sizes == (3, 3, 3):
                for pat in ternary_prisms(sizes):
                    form.add(*(-flags[h] for h in pat))
            else:
                forbid_pseudocube(form, flags, False)
        # Tuples shattering a given pair have rank at most one.
        for pair in GROUPS[2]:
            flags = [shattered(axes, h, pair) for h in letters]
            bound(form, flags, sum(sizes)-2)
            for h, v in zip(letters, flags):
                for ids in combinations(axes, 2):
                    form.add(-v, shattered(ids, projection(h, ids), pair))
        for t in GROUPS[4]:
            form.add(-shattered((), (), t))
        for w, v in union((0,), (0,)).items():
            form.add(v if w in support else -v)
        # Every first-tag value costs at least two triples by the local
        # tests. For this branch the fixed value has cost exactly two.
        for axis in (range(2) if first_pure else [0]):
            for a in range(sizes[axis]):
                ts = [shattered((axis,), (a,), t) for t in GROUPS[3]]
                bound(form, [-v for v in ts], 10-quota)
                bound(form, ts, 10 - quota*(sizes[axis]-1))
        all_bits = union((), ())
        for w, v in all_bits.items():
            at_least(v, [all_bits[w ^ (1 << j)] for j in BITS], 3)
    else:
        for v in union((), ()).values():
            form.add(v)

    for pairs,cap in constraints:
        vals=[shattered(axes,h,j) for h in letters for j in pairs]
        bound(form, vals, cap)
    if special:
        from aalast import restrict
        restrict(form,rows,union,shattered,special)
    if symmetry:
        # Compare with relabelings using one common order on all cells.
        # A lexicographically greatest representative satisfies them all.
        order = sorted(domain, key=lambda w: (w not in support,
                        sum((w ^ (1 << j)) in support for j in BITS), w))
        order_keys = [(h, w) for w in order for h in letters]

        def symmetry_test(move, length=None):
            lex_max(form, ((rows[h, w], rows[move(h), w]) for h, w in order_keys), length)

        for j in axes:
            k = 2 if labels[j] == "T" else sizes[j]
            start = 1 if full and j == 0 else 0
            for i in range(start, k-1):
                def change(h):
                    x = h[j]
                    return h[:j] + (2*i+1-x if i <= x <= i+1 else x,) + h[j+1:]
                symmetry_test(change, 54)
        if kinds[0] == kinds[1]:
            symmetry_test(lambda h: h[:-2] + (h[-1], h[-2]), 54)
    form.write(path)
    return form.variables, form.clauses


def regenerate(row, cnf):
    return encode(row["q"], row["mask"], cnf)


if __name__ == "__main__":
    from replay_proofs import replay
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("planes", type=Path, help="output of five_bit_planes")
    parser.add_argument("checker", type=Path, help="drat-trim executable")
    args = parser.parse_args()
    expected = tasks(args.planes)
    manifest = BASE / "five_bit_proofs.json"
    records = json.loads(manifest.read_text())
    actual = [(r["q"], r["mask"]) for r in records]
    if actual != expected:
        raise RuntimeError("case list differs from enumerated masks")
    replay(str(args.checker.resolve()), BASE / "five_bit_proofs.tar.xz",
           manifest, regenerate=regenerate)
