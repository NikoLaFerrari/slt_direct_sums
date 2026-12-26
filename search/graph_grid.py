"""Finite certificate for Graph dimension via two cost tables. Standard library only."""
import re
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path

MASKS = range(64)
# One digit per cost in mask order. These data are also compared with the
# typeset lists when the accompanying TeX source is available.
ROWS = (
    "0161666661663662126212226266626666666666626666661262666662662666",
    "0626163616116636662666666666666622221626362236226626162666666622",
    "0636666623332622666666666666262613226626112126216626666666266621",
    "0363223266666266132211216322626166666262666662666362662166666666",
)
TOTALS = ((0, 8, 27, 40, 30, 12, 2), (0, 12, 36, 41, 28, 9, 1))
COUNTS = ((1, 12, 46, 5), (1, 12, 38, 13))
SPLIT = (33776966594, 33774358479)


def submasks(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0


def source_check():
    tex = Path(__file__).resolve().parents[1] / "tex" / "graph_grid.tex"
    if not tex.exists():
        print("Source unavailable. Checking embedded tables alone.")
        return
    lines = re.findall(r"&([123])&\$([0-9,]+)\$", tex.read_text())
    assert len(lines) == 12
    for i, row in enumerate(ROWS):
        for j in range(3):
            cost, sets = lines[3*i+j]
            assert int(cost) == j + 1
            assert list(map(int, sets.split(","))) == [x for x in MASKS if row[x] == cost]
    print("All 12 printed mask lists agree with the cost strings.")


def admissible(row):
    assert len(row) == 64 and row[0] == 0 and min(row) >= 0 and max(row) <= 6
    maximal = [0]*7
    for s in range(1, 64):
        j = s.bit_count()
        trace = {x & s for x in MASKS if row[x] < j}
        assert len(trace) < 1 << j
        maximal[j] = max(maximal[j], len(trace))
        # Also enumerate all extensions of every possible prescription.
        forced = {t for t in submasks(s)
                  if min(row[t + z] for z in submasks(63 - s)) >= j}
        assert forced == set(submasks(s)) - trace and forced
    print("  Maximum trace sizes at thresholds 1 to 6", maximal[1:])


def union_costs(c, e):
    w = [13]*64
    for x, y in product(MASKS, repeat=2):
        w[x | y] = min(w[x | y], c[x] + e[y])
    # If x is the first row, the second is t minus x, plus any subset of x.
    for t in MASKS:
        assert w[t] == min(c[x] + e[t-x+z] for x in submasks(t) for z in submasks(x))
    return w


def table_checks():
    rows = [list(map(int, s)) for s in ROWS]
    for row in rows:
        admissible(row)
    for h in range(2):
        w = union_costs(*rows[2*h:2*h+2])
        counts = tuple(w.count(j) for j in range(4))
        v = tuple(sum(w[t] for t in MASKS if t.bit_count() == j) for j in range(7))
        assert counts == COUNTS[h] and sum(counts) == 64 and v == TOTALS[h]
        a = [Q(x, comb(6, j)) for j, x in enumerate(v)]
        der = [6 * comb(5, j) * (a[j+1] - a[j]) for j in range(6)]
        if h == 0:
            assert min(der) >= 0
            assert w[45] == 2 and (9 | 36) == 45 and rows[0][9] == rows[1][36] == 1
        else:
            assert min(der[:2]) > 0 and max(der[2:]) < 0 and sum(der) == -22
        at_split = sum(x * 29**j * 22**(6-j) for j, x in enumerate(v))
        assert at_split == SPLIT[h]
        print("  Pair", h, "cost counts", counts, "totals by size", v)
        print("  Derivative coefficients", list(map(int, der)), "split numerator", at_split)
    den = max(SPLIT)
    lower = Q(12*51**6, den)
    assert lower > Q(25, 4)
    assert 47**94 * 347**347 * 244**244 > 206**206 * 188**188 * 291**291
    print("Lower bound", lower, "approximately", float(lower))


def grid_checks():
    # Exhaust binary loads on 3 by 3 grids, before handing off any cells.
    # An expensive line is one with load larger than 1. Permit one expensive
    # row and one expensive column. Replacing a cell costs at most one.
    rows = [7 << (3*i) for i in range(3)]
    cols = [73 << i for i in range(3)]
    def marks(x, lines):
        bad = [s for s in lines if (x & s).bit_count() > 1]
        return sum(bad) if len(bad) <= 1 else None
    aa = [(x, marks(x, rows)) for x in range(512)]
    bb = [(x, marks(x, cols)) for x in range(512)]
    n = 0
    for (a, u), (b, v) in product(aa, bb):
        if u is None or v is None:
            continue
        new_a = (a & ~u) | v
        new_b = (b | u) & ~v
        assert all((s & new_a).bit_count() <= 2 for s in rows)
        assert all((s & new_b).bit_count() <= 2 for s in cols)
        n += 1
    print("Binary 3 by 3 grids repaired", n)
    # Independent fractional handoffs with column priority.
    grid = [Q(i, 8) for i in range(9)]
    for a, b, x, y in product(grid, repeat=4):
        assert (1-x)*(1-y)*a + y <= (1-x)*a + y
        assert (1-x)*(1-y)*b + x*(1-y) <= (1-y)*b + x
    print("Fractional handoff instances", len(grid)**4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    source_check()
    table_checks()
    grid_checks()
    print("All finite checks passed.")

