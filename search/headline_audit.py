"""Independent stress cases for the six-paper audit. Standard library only.

Run with python3 -B search/headline_audit.py and assertions enabled.
Small instances do not certify a uniform limit or a minimax theorem.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import re


def pair_game(mu, f, g, n):
    """Solve the two-target fixed-law game by subset sums on raw histories."""
    assert sum(mu) == 1
    weights = []
    for row in product(range(len(mu)), repeat=n + 1):
        train, test = row[:-1], row[-1]
        if all(f[x] == g[x] for x in train) and f[test] != g[test]:
            weights.append(prod(mu[x] for x in row))
    # Every remaining observation can be predicted correctly for both targets.
    possible = {F(0)}
    for w in weights:
        possible |= {s + w for s in possible}
    total = sum(weights, F(0))
    return min(max(s, total - s) for s in possible), total / 2


def fixed_marginal():
    cases = 0
    for p in (F(1, 2), F(1, 3), F(5, 6)):
        for f, g in combinations(product((0, 1), repeat=2), 2):
            for n in range(1, 6):
                d, e = pair_game((p, 1-p), f, g, n)
                assert (d == 0) == all(x != y for x, y in zip(f, g))
                assert d == 2*e
                cases += 1
        for t in (F(1, 2), F(2, 3), F(3, 4), F(9, 10), F(1)):
            for n in range(1, 6):
                d, e = pair_game((p, (1-p)*t, (1-p)*(1-t)), (0, 0, 0), (0, 1, 1), n)
                assert d == (1-p)*p**n*t
                assert e == (1-p)*p**n/2
                cases += 1
    # Conditional label error L and distinct order count K are correlated.
    columns = [(F(int(x == y == 0 and z == 1), 2), 1 if x == y else 2)
               for x, y, z in product((0, 1), repeat=3)]
    joint = [(1-(1-u)*(1-v), i*j) for (u, i), (v, j) in product(columns, repeat=2)]
    actual = sum(l/m for l, m in joint) / len(joint)
    split = sum(l for l, m in joint)*sum(F(1, m) for l, m in joint) / len(joint)**2
    assert (actual, split) == (F(23, 256), F(279, 4096))
    print("Fixed-law pair games", cases, "joint extra term", actual, "false split", split)


def moves(rows, cols):
    """Peel singleton lines on a fully defined projection of a partial table."""
    a = {tuple(row[j] for j in cols) for row in rows
         if all(row[j] is not None for j in cols)}
    while a:
        old = len(a)
        for i in range(len(cols)):
            lines = Counter(x[:i]+x[i+1:] for x in a)
            a = {x for x in a if lines[x[:i]+x[i+1:]] > 1}
        if len(a) == old:
            return True
    return False


def ds(rows):
    n = len(rows[0])
    return max(d for d in range(n+1) if any(moves(rows, k) for k in combinations(range(n), d)))


def partial_product(A, B):
    return [tuple((a, b) if a is not None and b is not None else None
                  for a, b in product(x, y)) for x, y in product(A, B)]


def ordinary_ds():
    blank = [(None,)]
    split = [(0, None), (None, 1)]
    cube = list(product((0, 1), repeat=3))
    assert ds(split) == ds(blank) == 0
    assert ds(cube) == ds(partial_product(split, cube)) == 3
    assert ds(partial_product(blank, cube)) == 0
    print("Zero-dimensional partial factors with a three-cube", 3, 0)


def graph_tables():
    """Take the four tables straight from the typeset source.

    For each target enumerate assignments of its ones to left, right or
    both. Prove the density bounds by the Bernstein convex hull property
    on each side of the rational split, without a derivative test.
    """
    tex = Path(__file__).resolve().parents[1] / "tex" / "graph_grid.tex"
    rows = re.findall(r"&([123])&\$([0-9,]+)\$", tex.read_text(encoding="utf-8"))
    assert [int(j) for j, _ in rows] == [1, 2, 3] * 4
    tables = []
    for j in range(0, 12, 3):
        table = {0: 0}
        for c, masks in rows[j:j+3]:
            for x in map(int, masks.split(',')):
                assert 0 < x < 64 and x not in table
                table[x] = int(c)
        for mask in range(1, 64):
            # Directly exhibit a pattern at cost >= popcount(mask).
            k = mask.bit_count()
            assert any(all(c >= k or x & mask != y for x, c in table.items())
                       for y in range(64) if y & mask == y)
        tables.append(table)

    def cut(control):
        # De Casteljau subdivision in the density variable.
        a, b = [], []
        while control:
            a.append(control[0])
            b.append(control[-1])
            control = [(22*x + 29*y) / 51 for x, y in zip(control, control[1:])]
        return a, b[::-1]

    for h in range(2):
        c, e = tables[2*h:2*h+2]
        totals = [0]*7
        checked = 0
        for t in range(64):
            bits = [1 << i for i in range(6) if t >> i & 1]
            best = 12
            for where in product((1, 2, 3), repeat=len(bits)):
                x, y = (sum(w for w, u in zip(bits, where) if u & q) for q in (1, 2))
                best = min(best, c.get(x, 6) + e.get(y, 6))
                checked += 1
            totals[len(bits)] += best
        assert checked == 4096
        bound = 33776966594 if h == 0 else 33774358479
        restricted = cut([F(v, comb(6,j)) for j, v in enumerate(totals)])[h]
        assert max(restricted) == F(bound, 51**6)
        assert restricted[-1 if h == 0 else 0] == max(restricted)
        print("Graph tables from TeX", h, "totals", totals, "upper numerator", bound)
    assert 12*51**6*1000 > 6251*33776966594
    assert 47**94 * 347**347 * 244**244 > 206**206 * 188**188 * 291**291


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    ordinary_ds()
    fixed_marginal()
    graph_tables()
