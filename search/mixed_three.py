"""Reproduce the residual grid tests for a ternary position and three bits.

Read the 23 residual tests printed by mixed_three.cpp. Rebuild the formula
for each one and check its archived refutation with drat-trim. With
--relaxed, check the 18 ternary grids without mandatory row or column moves.
"""
import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

from five_bit_search import lex_max
from pure_support import cycles
from rank_budget import bound
from replay_proofs import replay
from search_ds import Formula, forbid_pseudocube, projection
from strengthen import ternary_prisms

BASE = Path(__file__).resolve().parent


def encode(path, kinds, mask, budget):
    """The three positions in order are A, the row and the column."""
    if kinds not in ("TTT", "TTQ", "TAA"):
        raise ValueError(kinds)
    form = Formula()
    add = form.add
    sizes = tuple(4 if k == "Q" else 3 for k in kinds)
    axes = bits = (0, 1, 2)
    words = range(8)

    @lru_cache(None)
    def labels(ids):
        return tuple(product(*(range(sizes[i]) for i in ids)))

    tuples = labels(axes)
    row = {(h, w): form.var() for w in words for h in tuples}

    @lru_cache(None)
    def disjunction(ls):
        if len(ls) == 1:
            return ls[0]
        v = form.var()
        add(-v, *ls)
        for x in ls:
            add(v, -x)
        return v

    def some(xs):
        return disjunction(tuple(xs))

    def every(xs):
        return -some(-x for x in xs)

    def needs(v, xs, n):
        for part in combinations(xs, len(xs) - n + 1):
            add(-v, *part)

    @lru_cache(None)
    def union(ids, h, w):
        return some(row[g, w] for g in tuples if projection(g, ids) == h)

    @lru_cache(None)
    def full(ids, h, group):
        positions = sum(1 << i for i in group)
        return every(some(union(ids, h, w) for w in words if w & positions == x)
                     for x in words if not (x & ~positions))

    add(*row.values())
    for h in tuples:
        for w in words:
            v = row[h, w]
            binary = [row[h, w ^ (1 << i)] for i in bits]
            moves = []
            for i, k in enumerate(kinds):
                present = some(row[h[:i] + (s,) + h[i+1:], w]
                               for s in range(sizes[i]) if s != h[i])
                if k == "Q" or (k == "T" and h[i] < 2):
                    add(-v, present)
                moves.append(present)
            needs(v, binary + moves, 4)
            needs(v, binary, 1)

    for w in words:
        v = union((), (), w)
        needs(v, [union((), (), w ^ (1 << i)) for i in bits], 2)

    # Exclude the four-dimensional witnesses containing three or two bits.
    for i in axes:
        for a, b in combinations(range(sizes[i]), 2):
            add(-full((i,), (a,), bits), -full((i,), (b,), bits))
    for ids in combinations(axes, 2):
        boxes = cycles([sizes[i] for i in ids])
        for pair in combinations(bits, 2):
            present = {h: full(ids, h, pair) for h in labels(ids)}
            for box in boxes:
                add(*(-present[h] for h in box))

    # For one bit, forbid a pseudocube in the triples carrying both values.
    # In the ternary case only the minimal even subsets are needed here.
    for i in bits:
        present = {h: full(axes, h, (i,)) for h in tuples}
        if kinds != "TTQ":
            for box in ternary_prisms(sizes):
                add(*(-present[h] for h in box))
        else:
            forbid_pseudocube(form, present, False)
    for pair in combinations(bits, 2):
        bound(form, [full(axes, h, pair) for h in tuples], sum(sizes)-2)

    # Each mixed pair contributes one for at least two active levels of A
    # and one more for three. Enumerate pairs in a fixed order for replay.
    @lru_cache(None)
    def levels(xs):
        return tuple(some(every(part) for part in combinations(xs, k))
                     for k in range(2, len(xs)+1))

    cells = (1, 2)
    cost = []
    for h in labels(cells):
        cost.extend(full(cells, h, pair) for pair in combinations(bits, 2))
        for i in bits:
            xs = tuple(full(cells + (0,), h + (s,), (i,)) for s in range(3))
            cost.extend(levels(xs))
    bound(form, cost, budget)
    for a in range(3):
        for v in words:
            atom = union((0,), (a,), v)
            add(atom if mask >> (a*8+v) & 1 else -atom)

    def compare(fn):
        lex_max(form, ((v, row[fn(h), w]) for (h, w), v in row.items()), 100)

    for i in cells:
        for a, b in combinations(range({"Q": 4, "T": 2, "A": 3}[kinds[i]]), 2):
            def swap(h):
                z = a if h[i] == b else b if h[i] == a else h[i]
                return h[:i] + (z,) + h[i+1:]
            compare(swap)
    if kinds != "TTQ":
        compare(lambda h: (h[0], h[2], h[1]))
    form.write(path)
    return form.variables, form.clauses


def regenerate(rec, output):
    sizes = encode(output, rec["kinds"], rec["mask"], rec["budget"])
    if sizes != (rec["variables"], rec["clauses"]):
        raise RuntimeError(f"formula size mismatch at {rec['mask']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=Path, help="output of mixed_three.cpp")
    parser.add_argument("checker", type=Path, help="path to drat-trim")
    parser.add_argument("--relaxed", action="store_true",
                        help="check the 18 cases with both other ternary tags unrestricted")
    args = parser.parse_args()
    expected = [(s, int(m), int(w)) for s, m, w in
                (line.split() for line in args.cases.read_text().splitlines())]
    if len(expected) != 23 or len(set(expected)) != 23:
        raise RuntimeError("expected all cases emitted by mixed_three.cpp")
    base = BASE/"mixed_three_proofs"
    required = 23
    if args.relaxed:
        expected = [("TAA", m, w) for k, m, w in expected if k == "TTT"]
        base = BASE/"mixed_three_relaxed_proofs"
        required = 18
    manifest = base.with_suffix(".json")
    records = json.loads(manifest.read_text())
    actual = [(r["kinds"], r["mask"], r["budget"]) for r in records]
    if (len(expected) != required or actual != expected
            or len({r["proof"] for r in records}) != len(records)):
        raise RuntimeError("expected exactly the cases emitted by mixed_three.cpp")
    replay(str(args.checker.resolve()), base.with_suffix(".tar.xz"),
           manifest, regenerate=regenerate)


if __name__ == "__main__":
    main()
