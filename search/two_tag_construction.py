"""Verify the explicit two-tag template and its seven-input realizations.

Python 3.10+ and the standard library suffice. --full also computes product
cores from the unrestricted Cartesian products, using construct.py.
"""
from collections import Counter
from itertools import combinations, product
import argparse

# For a positive triple, bit 3*a+b specifies the tag pair (a,b).
TABLE = {111: 219, 112: 195, 131: 351, 132: 239, 211: 390, 212: 499,
         222: 427, 223: 431, 232: 216, 322: 415, 323: 351, 332: 63, 333: 350}

# This second example also tolerates adding all words of support at most
# one after dropping either tag. It is not used to build the large class.
VARIANT = {121: 27, 122: 351, 131: 427, 132: 415, 211: 390, 212: 382,
           213: 504, 223: 360, 231: 431, 232: 495, 312: 350, 313: 379,
           322: 351, 323: 351}

# Every row of this third template has four or five moves.
FOUR_MOVES = {111: 45, 113: 45, 122: 245, 123: 445, 131: 63,
              132: 245, 212: 195, 231: 325, 232: 455, 311: 365,
              312: 216, 313: 438, 322: 245, 323: 438, 331: 360}

HISTORY = [
    [102, 96, 92, 87, 82, 75, 68, 56, 39, 22, 8],
    [101, 94, 90, 84, 78, 74, 68, 57, 44, 30, 18, 8, 2],
    [90, 79, 68, 58, 48, 36, 23, 10, 2],
    [92, 83, 76, 71, 60, 47, 39, 29, 20, 13, 6, 1],
    [91, 81, 69, 59, 47, 32, 18, 6],
]


def digits(n):
    return tuple(map(int, str(n)))


def delete(w, i):
    return w[:i] + w[i + 1:]


def peel(rows):
    """Simultaneously discard all rows on at least one singleton line."""
    hist = []
    rows = set(rows)
    while rows:
        hist.append(len(rows))
        axes = range(len(next(iter(rows))))
        deg = [Counter(delete(w, j) for w in rows) for j in axes]
        rows = {w for w in rows if all(deg[j][delete(w, j)] > 1 for j in axes)}
        if len(rows) == hist[-1]:
            break
    return rows, hist


def layer(table, a, b):
    # Symmetric difference of boxes, so every line has even size.
    p = set()
    for word, mask in table.items():
        if mask & (1 << (3*a + b)):
            p.symmetric_difference_update(product(*((0, x) for x in digits(word))))
    return p


def local(table):
    v = set()
    for a, b in product(range(3), repeat=2):
        p = layer(table, a, b)
        assert p and peel(p)[0] == p
        assert all(m % 2 == 0 for i in range(3)
                   for m in Counter(delete(w, i) for w in p).values())
        v.update((a, b, *w) for w in p)
    assert {w[2:] for w in v if 0 not in w[2:]} == set(map(digits, table))
    for k in table:
        g = {w[:2] for w in v if w[2:] == digits(k)}
        assert g and peel(g)[0] == g
    for i in range(5):
        d = {delete(w, i) for w in v}
        core, hist = peel(d)
        assert not core
        if table == TABLE:
            assert hist == HISTORY[i]
        if table == VARIANT and i < 2:
            d.update((t, *w) for t in range(3) for w in product(range(4), repeat=3)
                     if w.count(0) >= 2)
            assert not peel(d)[0]
    return v


def activity(rows):
    axes = range(len(next(iter(rows))))
    lines = [Counter(delete(w, j) for w in rows) for j in axes]
    return {w: sum(lines[j][delete(w, j)] > 1 for j in axes) for w in rows}


def minimum_moves(rows, need):
    """Largest subset in which every row has at least need moves."""
    rows = set(rows)
    while rows:
        new = {w for w, count in activity(rows).items() if count >= need}
        if new == rows:
            break
        rows = new
    return rows


def forced_rows(rows, need):
    """Rows present in every nonempty subset of the required minimum degree."""
    return {w for w in rows if not minimum_moves(rows - {w}, need)}


def check_extra_input():
    v = local(FOUR_MOVES)
    assert len(v) == 172
    assert Counter(activity(v).values()) == {4: 47, 5: 125}
    required = forced_rows(v, 4)
    assert len(required) == 75
    cube = set(product((0, 1), (0, 3), (0, 1)))
    for r in cube:
        tags = (1, 2) if r == (0, 3, 0) else (0, 1)
        assert tags + r in required
    assert peel(w[2:] for w in required)[0] == cube
    print("172 rows, 75 forced rows and all eight corners verified.")


def global_class(v):
    rows = []
    for support in combinations(range(6), 3):
        for a, b, x, y, z in sorted(v):
            w = [0] * 6
            for i, t in zip(support, (x, y, z)):
                w[i] = t
            rows.append(((support, a), (support, b), *w))
    return rows


def projections(rows, size):
    for keep in combinations(range(len(rows[0])), size):
        core, _ = peel(tuple(w[i] for i in keep) for w in rows)
        if core:
            yield keep, len(core)


def shadow(v, tag):
    return {(w[tag], *w[2:]) for w in v}


def check_exchanges(v):
    absent = set()
    private = set()
    for tag in range(2):
        t = shadow(v, tag)
        n = Counter(w[1:] for w in t)
        assert len(t) == (101, 102)[tag]
        assert all(min(w) == 0 for w in n if n[w] == 1)
        for w in product(range(4), repeat=3):
            if w.count(0) >= 2:
                assert n[w]
            if w.count(0) != 1:
                continue
            pair = delete(w, w.index(0))
            if n[w] == 1:
                private.add(pair)
            elif not n[w]:
                absent.add(pair)
        # Directly check every way of replacing an unused ordinary position.
        for h in combinations(range(6), 3):
            for w in n:
                if n[w] != 1:
                    continue
                by_input = dict(zip(h, w))
                for i in h:
                    if by_input[i]:
                        continue
                    for j in set(range(6)) - set(h):
                        new = sorted(set(h) - {i} | {j})
                        assert n[tuple(by_input.get(k, 0) for k in new)] >= 1
    assert private == set(map(digits, [11, 22, 32, 33]))
    assert absent == set(map(digits, [12, 13, 21, 31]))


def check_products(rows):
    from construct import Product
    p = [sorted({delete(w, 1-tag) for w in rows}) for tag in range(2)]
    for i, j in product(range(2), repeat=2):
        obj = Product(p[i], p[j]).solve()
        assert len(obj) == 20 * (101+i) * (101+j)
        assert all(set(x[0][0]).isdisjoint(y[0][0]) for x, y in obj.pairs())
        print(f"Retaining {('A', 'B')[i]} and {('A', 'B')[j]} gives {len(obj):,} joint rows.")
    obj = Product(rows, rows).solve()
    assert not obj
    print(f"All eight aligned inputs, core sizes by pass {obj.history}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help=__doc__)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate checks are enabled.")
    v = local(TABLE)
    assert len(v) == 186 and len(local(VARIANT)) == 178
    check_extra_input()
    check_exchanges(v)
    rows = global_class(v)
    assert len(set(rows)) == len(rows) == 3720
    assert next(projections(rows, 3), None) and not list(projections(rows, 4))
    print("All three local examples passed. The 3,720-row class has DS exactly three.")
    print("Every required exchange of ordinary positions passed.")
    if args.full:
        check_products(rows)


if __name__ == "__main__":
    main()
