#!/usr/bin/env python3
"""Check all row systems on two to four effective columns.

The row table is taken from the paper. Probabilities are normalized by
the sum of each weight vector. Lower bounds sum over ordered triples.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import re


def require(test, *why):
    if not test:
        raise ArithmeticError(why)


def score(rows, weights):
    require(len(rows) == len(weights) and min(weights) > 0)
    require(len(set(rows)) == len(rows) and len({len(r) for r in rows}) == 1)
    y = [tuple(map(int, row)) for row in rows]
    d = sum(weights)
    m = [3*sum(a*b for a, b in zip(weights, col)) for col in zip(*y)]
    total = 0
    for i, j, k in product(range(len(y)), repeat=3):
        value = max(abs(d*(a+b+c)-p) for a, b, c, p in zip(y[i], y[j], y[k], m))
        total += weights[i]*weights[j]*weights[k]*value
    return F(total, 3*d**4)


def table():
    paper = Path(__file__).resolve().parents[1] / "tex" / "uniform_ambiguity.tex"
    raw = re.findall(r"^\\rowtest\{(\w+)\}\{([01 ]+)\}\{([0-9 ]+)\}\{(\d+/\d+)\}",
                     paper.read_text(), re.M)
    patterns = {}
    for key, bits, weights, expected in raw:
        require(key not in patterns)
        rows = bits.split()
        actual = score(rows, list(map(int, weights.split())))
        require(actual == F(expected), key, expected, actual)
        if key == "P3":
            require(actual == F(43, 128))
        elif key == "P4":
            require(actual == F(3, 8))
        elif key == "S":
            require(actual > F(33, 100))
        elif key == "L":
            require(actual > F(36, 100))
        else:
            require(actual > F(753, 2000), key)
        if key in {"A", "C", "E", "F"} or key.startswith("X"):
            require(actual > F(942, 2500), key)
        if key == "D":
            better = score(rows, [10, 10, 12, 11, 3])
            require(better == F(421739, 1119364) and better > F(9419, 25000))
            print(f"D with improved weights  {better}")
        patterns[key] = rows
        print(f"{key}  {actual}")
    require(set(patterns) == set("SLABCDEF") | {"P3", "P4"} | {f"X{i}" for i in range(1, 6)})
    require(patterns["P3"] == ["100", "010", "001"])
    require(patterns["P4"] == ["1000", "0100", "0010", "0001"])
    return patterns


def pack(rows):
    return sum(1 << int(row, 2) for row in set(rows))


def images(rows):
    """Permute columns and independently interchange their zero and one."""
    m = len(rows[0])
    for perm in permutations(range(m)):
        reordered = [int("".join(row[j] for j in perm), 2) for row in rows]
        for x in range(1 << m):
            yield sum(1 << (r ^ x) for r in reordered)


def closure(m, patterns, upwards):
    """All supersets or all subsets of the transformed patterns."""
    ok = bytearray(1 << (1 << m))
    for rows in patterns:
        require(all(len(s) == m for s in rows))
        for mask in images(rows):
            ok[mask] = 1
    for row in range(1 << m):
        step = 1 << row
        for start in range(0, len(ok), 2*step):
            for i in range(start, start+step):
                if upwards:
                    ok[i+step] |= ok[i]
                else:
                    ok[i] |= ok[i+step]
    return ok


def systems(m, q):
    """All possible sets of available rows, even with arbitrarily many inputs."""
    parts = {pack(["".join(str(int(b == y)) for b in a) for y in range(q)])
             for a in product(range(q), repeat=m)}
    masks = {0}
    for b in parts:
        masks |= {a | b for a in masks}
    return masks - {0}


def effective(m, rows):
    return all({r[i] == r[j] for r in rows} == {True, False}
               for i, j in combinations(range(m), 2))


def systems_check(p):
    square = closure(2, [p["S"]], True)
    low = closure(3, [p["L"]], True)
    envelope = closure(3, ["000 100 010 001 011".split(), "100 010 001 011 101 110".split()], False)
    high = closure(3, [p[k] for k in "AB"], True)
    parity = closure(3, [p["A"]], True)
    # This independent check deliberately uses just one of the five
    # extension laws. The other four simplify the proof by hand.
    four = closure(4, [p[k] for k in ("C", "D", "E", "F", "X3")], True)
    for m in (2, 3, 4):
        for q in range(2, m+2):
            masks = systems(m, q)
            tested = 0
            for b in masks:
                rows = [f"{i:0{m}b}" for i in range(1 << m) if (b >> i) & 1]
                if not effective(m, rows) or not any(r.count("1") >= 2 for r in rows):
                    continue
                tested += 1
                if m == 2:
                    require(square[b], rows)
                elif m == 3:
                    require(high[b] or (low[b] and envelope[b]), rows)
                elif not four[b]:
                    require(any(parity[pack("".join(r[j] for j in cols) for r in rows)]
                                for cols in combinations(range(4), 3)), rows)
            print(f"{m} columns, {q} labels, {len(masks)} systems, {tested} effective with agreement")


def extension_check(p):
    pairs = "100 011 010 101 001 110".split()
    good = closure(4, [p[f"X{i}"] for i in range(1, 6)], True)
    counts = [0, 0, 0]
    for e in product("01", repeat=6):
        if all(e[i] == e[i+1] for i in (0, 2, 4)):
            counts[0] += 1
        else:
            rows = [r+c for r, c in zip(pairs, e)]
            if effective(4, rows):
                require(good[pack(rows)], rows)
                counts[1] += 1
            else:
                for i in range(6):
                    changed = rows.copy()
                    changed[i] = pairs[i]+str(1-int(e[i]))
                    require(good[pack(changed)], changed)
                counts[2] += 1
    require(counts == [8, 50, 6], counts)
    print("Fourth-column extensions, 8 constant on every pair, 50 direct, 6 repeated up to a flip")


if __name__ == "__main__":
    laws = table()
    systems_check(laws)
    extension_check(laws)
