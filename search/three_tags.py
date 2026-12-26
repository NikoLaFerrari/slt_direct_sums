"""Verify the three-tag construction in three_tags.pdf.

python search/three_tags.py
python search/three_tags.py --test

All compact checks use only the standard library. The explicit expansions
in --test use construct.py for a separate check on the uncompressed rows.
"""

from collections import Counter
from itertools import combinations, permutations, product
import argparse

# Four hexadecimal digits at a fixed x,y,a encode bits 4*b+c.
TABLE = """
00 2828 0800 0020 0030 0c00
01 4400 0000 a080 0000 c000
02 6c39 0a0a a0a0 0033 cc00
03 0011 020a 0000 0003 0000
10 0222 0220 0000 0003 0000
12 0aa0 0a93 0000 0033 0000
13 0a82 0ab3 0000 0033 0000
20 a0a0 0000 08a0 0000 cc00
21 c6a0 0000 6ea0 0000 cc00
22 6600 0000 6600 0000 0000
30 0a0a 0a20 0000 0033 0000
32 0099 0099 0000 0000 0000
33 0a93 0ab9 0000 0033 0000
40 8880 0000 0880 0000 c000
41 82a0 0000 cea0 0000 cc00
42 0aa0 0000 c6a0 0000 cc00
"""

# The digits must identify identical entries of (identity, d1, d2, d3).
# An empty string imposes no restriction.
FIX = (
    ("", "023", "013", "012", "123"),
    ("", "13", "0123", "02"),
    ("23", "0123", "0123", "0123", "0123"),
    ("02", "023", "123", "13"),
    ("0123", "013", "0123", "012"),
)
INPUTS = "XYABC"
MISSING = {(tuple(map(int, w)), INPUTS.index(i))
           for w, i in zip("13001 13013 21231 33103 41021 41033".split(), "CCAACC")}


def seed():
    result = set()
    for line in TABLE.strip().splitlines():
        xy, *layers = line.split()
        x, y = map(int, xy)
        for a, code in enumerate(layers):
            for b, c in product(range(4), repeat=2):
                if int(code, 16) >> (4*b+c) & 1:
                    result.add((x, y, a, b, c))
    return result


def omit(w, i):
    return w[:i] + w[i+1:]


def fixed(d, block):
    return len({d[int(j)] for j in block}) <= 1


def flags(columns, row, labels=FIX):
    # For every possible binary difference, count how many positions change.
    result = set()
    for t in product(range(2), repeat=3):
        changed = [j for j, (i, a) in enumerate(zip(columns, row))
                   if not fixed((0,) + t, labels[i][a])]
        if len(changed) == 1:
            result.add(changed[0])
    return result


def project(rows, columns):
    return {tuple(w[i] for i in columns) for w in rows}


def counters(rows):
    return [Counter(omit(w, j) for w in rows)
            for j in range(len(next(iter(rows))))]


def moves(w, counts, extra):
    return {j for j, c in enumerate(counts)
            if j in extra or c[omit(w, j)] > 1}


def trim(rows, extra, threshold):
    """Simultaneously discard all rows with too few available inputs."""
    rows = set(rows)
    sizes = [len(rows)]
    while rows:
        counts = counters(rows)
        keep = {w for w in rows if len(moves(w, counts, extra[w])) >= threshold}
        if len(keep) == len(rows):
            break
        rows = keep
        sizes.append(len(rows))
    return rows, sizes


def joined_seed():
    """Join two renamed copies along the two prescribed X moves."""
    data = """
    08a 028 002
    1aa 168 0c3
    120 140 0c1
    049 140 009
    01b 168 173
    053 168 17b
    0c3 168 00b
    1b0 000 1b0
    173 168 1bb
    """
    codes = [int(s, 16) for s in data.split()]
    rows = {(x, y, a, b, c) for x, y, a, b, c in product(range(3), repeat=5)
            if codes[9*x+3*y+a] >> (3*b+c) & 1}
    assert len(rows) == 98
    counts = counters(rows)
    defects = {(w, i) for w in rows
               for i in range(5 if w[0]*w[1] else 2)
               if i not in moves(w, counts, set())}
    assert defects == {(tuple(map(int, w)), INPUTS.index(i))
                       for w, i in zip("11000 12011 12020 22221".split(), "XCCA")}

    def rename(mapping):
        cols = mapping.split()
        return {tuple(int(col[a]) for col, a in zip(cols, w)) for w in rows}

    first = rename("042 021 042 123 312")
    second = rename("013 023 031 210 130")
    assert len(first & second) == 4
    return first | second



def check():
    base = seed()
    assert base == joined_seed() and len(base) == 192
    cols = tuple(range(5))
    extra = {w: flags(cols, w) for w in base}
    counts = counters(base)
    missing = set()
    by_zeros = Counter()
    for w in base:
        before = moves(w, counts, set())
        assert {0, 1} <= before
        if w[0] and w[1]:
            missing.update((w, j) for j in set(cols)-before)
        after = moves(w, counts, extra[w])
        assert {0, 1} <= after
        assert not (w[0] and w[1]) or len(after) == 5
        by_zeros[w[:2].count(0), len(after)] += 1
    assert missing == MISSING
    assert by_zeros == {(0, 5): 108, (1, 5): 44, (1, 4): 26, (1, 3): 4,
                        (2, 5): 4, (2, 4): 2, (2, 3): 4}
    print("Base rows", len(base), "and six required repairs verified.")
    print("Activity by zero count", sorted(by_zeros.items()))
    for i, name in enumerate(INPUTS):
        keep = omit(cols, i)
        rows = project(base, keep)
        marks = {w: flags(keep, w) for w in rows}
        final, sizes = trim(rows, marks, 4)
        print("Omitting", name, sizes)
        assert not final
    # Every active count is at least three, and a positive pair gives a
    # pseudocube on the three tags when the two ordinary labels are fixed.
    core, sizes = trim(base, extra, 4)
    assert len(core) == 140
    print("At least four moves", sizes)
    forced = {w for w in core if not trim(core-{w}, extra, 4)[0]}
    assert len(forced) == 88
    eight = {(x, y, a, int(x == 1 and a == 3), 1)
             for x, y, a in product((0, 1), (2, 3), (1, 3))}
    assert eight <= forced
    print("All 88 compulsory base rows and the eight specified rows verified.")
    return base, extra


def expanded(base, group):
    """One explicit row per base word and parameter, using left cosets."""
    if group == "S3":
        values = list(permutations(range(3)))

        def ratio(x, y):
            return tuple(x[y.index(j)] for j in range(3))
    else:
        values = list(range(group))

        def ratio(x, y):
            return (x-y) % group

    identity = values[0]
    result = set()
    for t in product(values, repeat=3):
        g = (identity,) + t
        # In a block with common right multiplier, all ratios to
        # the first entry are unchanged and determine the coset.
        labels = []
        for options in FIX:
            labels.append([(a, tuple(ratio(g[int(i)], g[int(block[0])])
                                     for i in block[1:]))
                           for a, block in enumerate(options)])
        for w in base:
            result.add(tuple(u[a] for u, a in zip(labels, w)))
    return result


def test(base, extra):
    import construct

    for group in (2, 3, "S3"):
        q = 6 if group == "S3" else group
        table = expanded(base, group)
        widths = [len(set(c)) for c in zip(*table)]
        assert widths == [1+4*q**2, 1+2*q+q**3, q+4*q**3,
                          2*q+2*q**2, 2*q**2+2*q**3]
        assert len(table) == 192*q**3
        assert construct.dimension(table) == 3
        assert construct.active_counts(list(table)) == {
            5: 156*q**3, 4: 28*q**3, 3: 8*q**3}
        counts = counters(table)
        for w in table:
            available = moves(w, counts, set())
            assert {0, 1} <= available
            if w[0][0] and w[1][0]:
                assert len(available) == 5
        print("Expanded", group, "rows", len(table), "widths", widths)
        if group == 2:
            # Compare compact and explicit cores on every nonempty projection.
            for k in range(1, 6):
                for cols in combinations(range(5), k):
                    small = project(base, cols)
                    f = {w: flags(cols, w) for w in small}
                    expected = trim(small, f, k)[0]
                    actual = construct.peel(project(table, cols))
                    assert expected == {tuple(a for a, _ in w) for w in actual}
            for w in base:
                bare = tuple((a, (0,) * max(0, len(opts[a])-1))
                             for a, opts in zip(w, FIX))
                assert bare in table
                lifted = moves(bare, counts, set())
                assert lifted == moves(w, counters(base), extra[w])
    print("All 31 projected cores agree in the binary expansion.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O for the certificate checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true",
                        help="also construct three examples and test all projections")
    args = parser.parse_args()
    base_rows, marked = check()
    if args.test:
        test(base_rows, marked)
