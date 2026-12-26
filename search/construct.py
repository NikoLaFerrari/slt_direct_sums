"""Exact finite witness checks, including a compressed product-core algorithm.

Run with Python 3.10+ without optional libraries. A JSON input may be
{"left": [[...], ...], "right": [[...], ...]} for a full product or
{"pairs": [[[...], [...]], ...]} to restrict the permitted row pairs.
Each row is a sequence of labels, one per input. Run --test for small checks.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import random


def freeze(x):
    return tuple(map(freeze, x)) if isinstance(x, (tuple, list)) else x


def lines(rows, axis):
    groups = defaultdict(list)
    for k, row in enumerate(rows):
        groups[row[:axis] + row[axis + 1:]].append(k)
    return list(groups.values())


def active_counts(rows):
    a = [0] * len(rows)
    for i in range(len(rows[0])):
        for block in lines(rows, i):
            if len(block) > 1:
                for k in block:
                    a[k] += 1
    return Counter(a)


def peel(rows):
    """Ordinary set implementation, also used to cross-check the bit algorithm."""
    rows = set(rows)
    while rows:
        n = len(rows)
        for i in range(len(next(iter(rows)))):
            table = Counter(w[:i] + w[i + 1:] for w in rows)
            rows = {w for w in rows if table[w[:i] + w[i + 1:]] > 1}
        if len(rows) == n:
            break
    return rows


def projections(rows, size):
    """All shattered subsets of this size with their maximal witnesses."""
    if not rows:
        return
    for keep in combinations(range(len(next(iter(rows)))), size):
        core = peel(tuple(w[i] for i in keep) for w in rows)
        if core:
            yield keep, core


def dimension(rows):
    if rows:
        for d in range(len(next(iter(rows))), 0, -1):
            if next(projections(rows, d), None):
                return d
    return 0


def shift_masks(rows, i):
    """Group all right-factor i-neighbours by the difference of row indices."""
    masks = defaultdict(int)
    for block in lines(rows, i):
        for j, k in combinations(block, 2):
            masks[k - j] |= 1 << j
    return tuple(masks.items())


def expand(bits, masks):
    adj = 0
    for shift, starts in masks:
        adj |= ((bits >> shift) & starts) | ((bits & starts) << shift)
    return adj


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


class Product:
    """One integer bit set of possible right rows per left row."""
    def __init__(self, left, right, pairs=None):
        self.left = list(dict.fromkeys(left))
        self.right = list(dict.fromkeys(right))
        n, m = len(self.left), len(self.right)
        if not n or not m:
            raise ValueError("Both input classes must be nonempty.")
        self.d = len(self.left[0])
        if any(len(w) != self.d for w in self.left + self.right):
            raise ValueError("Inconsistent row lengths.")
        if pairs is None:
            self.bits = [(1 << m) - 1] * n
        else:
            ix = {x: j for j, x in enumerate(self.left)}
            iy = {y: k for k, y in enumerate(self.right)}
            self.bits = [0] * n
            for x, y in pairs:
                self.bits[ix[x]] |= 1 << iy[y]
        self.history = [len(self)]

    @classmethod
    def from_pairs(cls, pairs):
        pairs = list(pairs)
        return cls((x for x, _ in pairs), (y for _, y in pairs), pairs)

    def __len__(self):
        return sum(t.bit_count() for t in self.bits)

    def pairs(self):
        for x, t in zip(self.left, self.bits):
            for k in indices(t):
                yield x, self.right[k]

    def factors(self):
        active = 0
        for t in self.bits:
            active |= t
        return ([x for x, t in zip(self.left, self.bits) if t],
                [self.right[k] for k in indices(active)])

    def step(self, blocks, masks):
        # In a left line, right rows seen at least twice have a neighbour.
        # Those seen once need a different right row in the same right line.
        for block in blocks:
            seen = twice = 0
            for j in block:
                row = self.bits[j]
                twice |= seen & row
                seen |= row
            if seen == twice:
                continue
            good = twice | expand(seen, masks)
            for j in block:
                self.bits[j] &= good

    def solve(self):
        tables = [(lines(self.left, i), shift_masks(self.right, i))
                  for i in range(self.d)]
        while self.history[-1]:
            for blocks, masks in tables:
                self.step(blocks, masks)
            n = len(self)
            if n == self.history[-1]:
                break
            self.history.append(n)
        return self

    def report(self):
        print(f"Joint rows after successive passes {self.history}")
        if not self:
            return
        a, b = self.factors()
        for name, f in zip(("left", "right"), (a, b)):
            print(f"{name} factor has {len(f)} rows, DS {dimension(f)}, "
                  f"activity {dict(sorted(active_counts(f).items()))}")
        print("Joint alphabet sizes", [len({(x[i], y[i]) for x, y in self.pairs()})
                                       for i in range(self.d)])


def wang():
    cycles = ("00 01 10 12 21 22", "00 01 11 12 20 22", "00 02 10 11 21 22")
    for support in combinations(range(4), 2):
        for t, cycle in enumerate(cycles):
            for uv in cycle.split():
                word = [0] * 4
                for i, x in zip(support, uv):
                    word[i] = int(x)
                yield ((support, t), *word)


def test():
    rng = random.Random(127)
    for d in range(1, 5):
        ground = list(product(range(3), repeat=d))
        for _ in range(45):
            a = rng.sample(ground, rng.randint(1, min(30, len(ground))))
            b = rng.sample(ground, rng.randint(1, min(30, len(ground))))
            pairs = [(x, y) for x in a for y in b if rng.randrange(3)]
            c = Product(a, b, pairs).solve()
            assert {tuple(zip(x, y)) for x, y in c.pairs()} == peel(
                tuple(zip(x, y)) for x, y in pairs)
    f = list(wang())
    c = Product(f, f).solve()
    assert len(c) == 1944 and dimension(f) == 2
    w = [(x, y) for x, y in c.pairs() if x[0][1] or y[0][1]]
    assert len(w) == 1728 == len(Product.from_pairs(w).solve())
    u = Product.from_pairs([(x + (s, 0), y + (0, t))
                            for x, y in w for s, t in product(range(2), repeat=2)]).solve()
    assert len(u) == 6912 and [dimension(z) for z in u.factors()] == [3, 3]
    print("180 independent small tests passed. Wang's example and its seven-input extension passed.")
    u.report()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path, nargs="?")
    p.add_argument("--test", action="store_true")
    p.add_argument("--output", type=Path, help="write the complete surviving pairs as JSON")
    args = p.parse_args()
    if args.test:
        test()
    if args.input:
        data = json.loads(args.input.read_text())
        obj = (Product.from_pairs(freeze(data["pairs"])) if "pairs" in data
               else Product(freeze(data["left"]), freeze(data["right"])))
        obj.solve().report()
        if args.output and obj:
            args.output.write_text(json.dumps({"pairs": list(obj.pairs())}) + "\n")
    elif not args.test:
        p.print_help()
