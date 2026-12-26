"""Two local DS tables and the placement tests in private_input.pdf.

Run with Python 3.10+ and without -O. The --test flag builds the tables
for the groups of orders 2, 3 and the symmetric group on three letters.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product

from three_tags import counters, moves, omit, project, trim


# xyz, mask for 156, mask for 164. Bit 3a+b selects a box.
BOXES = """
112 195 195
113 371 371
132 455 239
133 325 361
212 499 499
213 6 6
222 427 427
223 198 198
232 216 216
313 325 325
322 443 443
323 406 406
332 27 63
333 27 0
"""
# Each string specifies blocks of equal multipliers. 0 is the identity.
# Use z in {0,2,3}. The entry for z=1 is unused.
FIX = {
    156: (("", "023", "013", "012"), ("", "013", "01", "023"),
          ("023", "012", "023"), ("013", "013", "013"),
          ("023", None, "0123", "01")),
    164: (("", "023", "03", "012"), ("", "013", "", "023"),
          ("023", "012", "0123"), ("03 12", "013", "013"),
          ("0123", None, "0123", "")),
}
COLS = (0, 1, 2, 3, 4)
NAMES = "XYABZ"


def seed(n):
    rows = set()
    for line in BOXES.strip().splitlines():
        code, m, p = line.split()
        x, y, z = map(int, code)
        mask = int(m if n == 156 else p)
        for a, b in product(range(3), repeat=2):
            if mask >> (3*a+b) & 1:
                rows.symmetric_difference_update(
                    product((0, x), (0, y), (a,), (b,), (0, z)))
    assert len(rows) == n
    return rows


def fixed(d, blocks):
    return all(len({d[int(j)] for j in word}) == 1 for word in blocks.split())


def flags(n, cols, row):
    out = set()
    for t in product(range(2), repeat=3):
        changed = [j for j, (i, a) in enumerate(zip(cols, row))
                   if not fixed((0,) + t, FIX[n][i][a])]
        if len(changed) == 1:
            out.add(changed[0])
    return out


def required(w):
    return {0, 1, 2, 3, 4} if w[0] and w[1] else {0, 1, 4}


def private_core(rows, free):
    rows = set(rows)
    while rows:
        counts = counters(rows)
        keep = {w for w in rows if required(w) <= moves(w, counts, free[w])}
        if len(keep) == len(rows):
            break
        rows = keep
    return rows


def defects(rows, free):
    counts = counters(rows)
    return {(w, i) for w in rows for i in {2, 3} - moves(w, counts, free[w])}


def placement(rows, missing, r, level, zero=0):
    """Forced extra moves when the other role is hidden.

    Level 0 keeps the positive letter. Level 1 includes zero.
    Level 2 includes all values of the requested tag as well.
    """
    used = (r, 2, 3, 4)
    words = project(rows, used)
    need = {((w[r],) + w[2:], j-1) for w, j in missing if w[r] != zero}
    if level >= 1:
        need |= {((zero,) + w[1:], j) for w, j in need}
    if level >= 2:
        keys = {(omit(w, j), j) for w, j in need}
        need = {(w, j) for w in words for j in (1, 2)
                if (omit(w, j), j) in keys}
    return {w: {j for j in (1, 2) if (w, j) in need} for w in words}


def check(n, verbose=True):
    rows = seed(n)
    counts = counters(rows)
    free = {w: flags(n, COLS, w) for w in rows}
    activities = Counter()
    repairs = {}
    for w in sorted(rows):
        before = moves(w, counts, set())
        assert {0, 1, 4} <= before
        if not required(w) <= before:
            repairs["".join(map(str, w))] = "".join(
                NAMES[i] for i in sorted(required(w)-before))
        after = moves(w, counts, free[w])
        assert required(w) <= after
        activities[w[:2].count(0), len(after)] += 1
        for d in product(range(2), repeat=3):
            assert not any(d) or not all(fixed((0,) + d, FIX[n][i][w[i]])
                                        for i in (2, 3))
    assert len(repairs) == {156: 7, 164: 6}[n]
    needed = set()
    for w in rows:
        for i in required(w) - moves(w, counts, set()):
            possibilities = {sum(x << j for j, x in enumerate(t))
                             for t in product(range(2), repeat=3) if any(t)
                             if all(k == i or fixed((0,) + t, FIX[n][k][a])
                                    for k, a in enumerate(w))}
            assert len(possibilities) == 1
            needed.update(possibilities)
    assert needed == ({1, 2, 4} if n == 156 else {1, 2, 3, 4})
    assert all(not private_core(rows - {w}, free) for w in rows)
    # On a single-role projection every free tag move can use one of
    # these compulsory directions. A, B jointly identify the parameter.
    for r in (0, 1):
        keep = (r, 2, 3, 4)
        for v in project(rows, keep):
            for i in flags(n, keep, v):
                assert i in (1, 2)
                assert any([j for j, (k, a) in enumerate(zip(keep, v))
                            if not fixed((0,) + tuple(b >> t & 1 for t in range(3)),
                                         FIX[n][k][a])] == [i] for b in needed)
    if verbose:
        print(n, "repairs", repairs, "activities", sorted(activities.items()))
    for i in COLS:
        cols = omit(COLS, i)
        words = project(rows, cols)
        auto = {w: flags(n, cols, w) for w in words}
        core, hist = trim(words, auto, 4)
        assert not core
        if verbose:
            print("omit", NAMES[i], hist)
    missing = defects(rows, free)
    residual = {}
    for r in (0, 1):
        for level in range(3):
            marks = placement(rows, missing, r, level)
            extra = {v: more | flags(n, (r, 2, 3, 4), v)
                     for v, more in marks.items()}
            keep, hist = trim(marks, extra, 4)
            residual[r, level] = keep
            if verbose:
                print("keep", NAMES[r], level, sum(map(len, marks.values())), hist)
    sizes = {156: (0, 73, 74, 0, 36, 77), 164: (0, 0, 75, 0, 0, 75)}
    assert tuple(map(len, residual.values())) == sizes[n]
    return rows, free, residual


def pair_test(explicit=False):
    """Cover the copies by pairs using 01112 and link the pairs using 03102."""
    n = 164
    base = seed(n)
    missing = defects(base, {w: flags(n, COLS, w) for w in base})
    assert {((0, 1, 1, 1, 2), 2), ((0, 3, 1, 0, 2), 2)} <= missing
    rows = {w[1:] for w in base}
    start, link = (1, 1, 1, 2), (0, 1, 0, 2)
    assert len(rows) == 80 and link in rows
    used = {(i, x) for w in rows for i, x in enumerate(w)}
    optional = sorted(used - set(enumerate(start)) - {(0, 0)})
    assert len(optional) == 8
    results = []
    failed = 0
    for changes in product((False, True), repeat=len(optional)):
        mask = {(1, 1)} | {a for flag, a in zip(changes, optional) if flag}
        extra = {}
        for w in rows:
            single = {i for i, x in enumerate(w) if (i, x) in mask}
            extra[w] = single if len(single) == 1 else set()
        if not trim(rows, extra, 4)[0]:
            failed += 1
        extra[link].add(1)
        keep, _ = trim(rows, extra, 4)
        assert link in keep
        results.append(len(keep))
        if explicit:
            # Build the two labeled copies. Delete along one input at a
            # time in a different order. Only the linking move is assumed.
            lifted = {tuple((x, int(bit and (i, x) in mask))
                            for i, x in enumerate(w))
                      for bit in (0, 1) for w in rows}
            actual = set(lifted)
            while actual:
                size = len(actual)
                for j in (3, 0, 2, 1):
                    mult = Counter(omit(w, j) for w in actual)
                    actual = {w for w in actual if mult[omit(w, j)] > 1
                              or (j == 1 and tuple(x for x, bit in w) == link)}
                if len(actual) == size:
                    break
            assert actual == {w for w in lifted if tuple(x for x, bit in w) in keep}
    assert (len(results), min(results), max(results), failed) == (256, 24, 77, 28)
    print("Paired copies", len(results), "sizes", min(results), "to", max(results),
          "empty without the linking move", failed)



def expanded(n, group):
    if group == "S3":
        values = list(permutations(range(3)))

        def ratio(x, y):
            return tuple(x[y.index(j)] for j in range(3))
    else:
        values = list(range(group))

        def ratio(x, y):
            return (x-y) % group

    base = seed(n)
    table = set()
    for t in product(values, repeat=3):
        g = (values[0],) + t
        labels = {(i, a): (a, tuple(ratio(g[int(j)], g[int(block[0])])
                                     for block in blocks.split() for j in block[1:]))
                  for i, options in enumerate(FIX[n])
                  for a, blocks in enumerate(options) if blocks is not None}
        table.update(tuple(labels[i, a] for i, a in enumerate(w)) for w in base)
    return table


def test(n, residual):
    import construct

    for group in (2, 3, "S3"):
        q = 6 if group == "S3" else group
        table = expanded(n, group)
        assert len(table) == n*q**3
        assert construct.dimension(table) == 3
        counts = counters(table)
        activity = Counter()
        for w in table:
            available = moves(w, counts, set())
            assert required(tuple(a for a, _ in w)) <= available
            activity[len(available)] += 1
        assert [activity[i] for i in (5, 4, 3)] == [
            v*q**3 for v in {156: (138, 14, 4), 164: (142, 16, 6)}[n]]
        widths = [len(set(c)) for c in zip(*table)]
        expected_widths = {
            156: [1+3*q**2, 1+2*q**2+q, 3*q**2, 3*q**2, q**2+q**3+q],
            164: [1+2*q**2+q, 2+2*q**2, 2*q**2+q**3, 3*q**2, 2*q**3+1],
        }
        assert widths == expected_widths[n]
        print("explicit", n, group, len(table), widths, dict(activity), flush=True)
        if group == 2:
            for k in range(1, 6):
                for cols in combinations(COLS, k):
                    words = project(seed(n), cols)
                    extra = {v: flags(n, cols, v) for v in words}
                    expected = trim(words, extra, k)[0]
                    actual = construct.peel(project(table, cols))
                    assert expected == {tuple(a for a, _ in w) for w in actual}
            missing = defects(table, {w: set() for w in table})
            for (r, level), base in residual.items():
                marks = placement(table, missing, r, level, (0, ()))
                keep, _ = trim(marks, marks, 4)
                assert len(keep) == len(base) * q**3
                assert {tuple(a for a, _ in w) for w in keep} == base


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    for number in FIX:
        _, _, remaining = check(number)
        if args.test:
            test(number, remaining)
    pair_test(args.test)
