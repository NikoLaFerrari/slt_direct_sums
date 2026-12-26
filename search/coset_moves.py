"""Search all group parameters attached to a fixed base table.

The input is a JSON object with rows, k, required and optionally fixed.
Each required entry is [row index, input index]. Each fixed entry
[input index, base label] must reveal no part of the parameter. All indices
start at zero. The test forbids pseudocubes on k inputs. Base labels are
integers. See three_tags.pdf for the completeness theorem.

Use --example for a positive input or --test for independent checks.
No optional Python packages are needed.
"""

from itertools import combinations, product
import argparse
import json
import random


class LimitReached(Exception):
    pass


def omit(w, i):
    return w[:i] + w[i+1:]


class Projection:
    """An induced move graph with a set of possible moves inside each cell."""

    def __init__(self, base, cols):
        words = sorted({tuple(w[i] for i in cols) for w in base})
        self.count = len(words)
        self.bits = (1 << len(words))-1
        self.axes = []
        self.labels = [tuple(zip(cols, w)) for w in words]
        for j in range(len(cols)):
            lines = {}
            for r, w in enumerate(words):
                lines.setdefault(omit(w, j), []).append(r)
            self.axes.append([line for line in lines.values()])

    def additions(self, mask):
        result = [0]*len(self.axes)
        for r, row in enumerate(self.labels):
            seen = -1
            for i, t in enumerate(row):
                if t in mask:
                    if seen >= 0:
                        seen = -1
                        break
                    seen = i
            if seen >= 0:
                result[seen] |= 1 << r
        return tuple(result)

    def alive(self, added):
        live = self.bits
        while live:
            old = live
            for groups, flags in zip(self.axes, added):
                for line in groups:
                    single = -1
                    for r in line:
                        if live >> r & 1:
                            if single >= 0:
                                break
                            single = r
                    else:
                        if single >= 0 and not (flags >> single & 1):
                            live ^= 1 << single
            if live == old:
                break
        return live


def exposure(rows, masks):
    """Expand a list of independent bits into the actual finite class."""
    enc = {(i, x): sum(1 << j for j, mask in enumerate(masks) if (i, x) in mask)
           for i, col in enumerate(zip(*rows)) for x in set(col)}
    return {tuple((x, z & enc[i, x]) for i, x in enumerate(w))
            for z in range(1 << len(masks)) for w in rows}


class Problem:
    def __init__(self, rows, k, required, fixed=()):
        self.rows = [tuple(w) for w in rows]
        if not rows or len(set(self.rows)) != len(rows):
            raise ValueError("Supply a nonempty list of distinct rows")
        n = len(rows[0])
        if not 1 <= k <= n or any(len(w) != n for w in rows):
            raise ValueError("Bad projection size or inconsistent row lengths")
        if not all(isinstance(a, int) for w in rows for a in w):
            raise ValueError("Use integer labels")
        self.k = k
        self.labels = {(i, x) for w in rows for i, x in enumerate(w)}
        self.fixed = {tuple(t) for t in fixed}
        if not self.fixed <= self.labels:
            raise ValueError("A fixed symbol does not occur")
        self.need = set()
        for r, i in required:
            if not (0 <= r < len(rows) and 0 <= i < n):
                raise ValueError("Invalid row or input index")
            w = self.rows[r]
            if not any(w != v and omit(w, i) == omit(v, i) for v in self.rows):
                self.need.add((r, i))
        self.projections = [Projection(self.rows, cols)
                            for cols in combinations(range(n), k)]
        self.visited = 0

    def options(self, r, i):
        w = self.rows[r]
        on = (i, w[i])
        if on in self.fixed:
            return
        off = self.fixed | {(j, x) for j, x in enumerate(w) if j != i}
        free = sorted(self.labels - off - {on})
        for d in range(len(free)+1):
            for absent in combinations(free, d):
                yield self.labels - off - set(absent)

    def covered(self, mask, todo):
        return {(r, i) for r, i in todo
                if [j for j, x in enumerate(self.rows[r]) if (j, x) in mask] == [i]}

    def safe(self, masks):
        for p in self.projections:
            current = (0,)*self.k
            for m in masks:
                current = tuple(a | b for a, b in zip(current, p.additions(m)))
            if p.alive(current):
                return False
        return True

    def search(self, limit=0):
        """Return a list of masks, None for impossible or raise LimitReached."""
        self.visited = 0
        if not self.safe([]):
            return None

        def visit(todo, answer, flags):
            if not todo:
                return answer
            for m in self.options(*min(todo)):
                if limit and self.visited >= limit:
                    raise LimitReached
                self.visited += 1
                new = []
                for p, prev in zip(self.projections, flags):
                    now = tuple(a | b for a, b in zip(prev, p.additions(m)))
                    if p.alive(now):
                        break
                    new.append(now)
                else:
                    left = todo - self.covered(m, todo)
                    result = visit(left, answer + [m], new)
                    if result is not None:
                        return result
            return None

        return visit(self.need, [], [(0,)*self.k for _ in self.projections])


def example():
    import three_tags

    rows = sorted(three_tags.seed())
    required = [[r, i] for r, w in enumerate(rows)
                for i in range(5 if w[0] and w[1] else 2)]
    return dict(rows=rows, required=required, k=4, fixed=[[0, 0], [1, 0]])


def self_test():
    import construct

    p = Problem(**example())
    masks = p.search()
    assert len(masks) == len(p.need) == 6 and p.safe(masks)
    b = exposure(p.rows, masks)
    assert len(b) == 12288 and construct.dimension(b) == 3
    print("Found six bits in", p.visited, "trials. Verified 12,288 explicit rows.")

    rng = random.Random(160022)
    words = list(product(range(2), repeat=3))
    total = 0
    yes = 0
    for _ in range(120):
        rows = rng.sample(words, rng.randrange(1, 9))
        required = [(rng.randrange(len(rows)), rng.randrange(3))
                    for _ in range(rng.randrange(1, 3))]
        k = rng.choice((2, 3))
        fixed = rng.sample(sorted({(i, a) for w in rows for i, a in enumerate(w)}),
                           rng.randrange(3))
        s = Problem(rows, k, required, fixed)
        answer = s.search()
        exhaustive = False
        # Independently enumerate zero, one or two arbitrary masks,
        # expand the rows and check their dimension and required moves.
        allowed = sorted(s.labels - s.fixed)
        candidates = [{x for j, x in enumerate(allowed) if t >> j & 1}
                      for t in range(1 << len(allowed))]
        for trial in product(candidates, repeat=len(required)):
            t = exposure(s.rows, trial)
            assert s.safe(trial) == (construct.dimension(t) < k)
            total += 1
            if not s.safe(trial):
                continue
            if all(any(v[i] != (rows[r][i], 0) and
                       omit(v, i) == tuple((x, 0) for x in omit(rows[r], i))
                       for v in t) for r, i in required):
                exhaustive = True
                break
        assert exhaustive == (answer is not None)
        if answer is not None:
            assert s.safe(answer)
            assert not (s.need - set().union(*(s.covered(m, s.need) for m in answer)))
            yes += 1
    print("Explicit mask trials", total, "over 120 instances. Feasible", yes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?")
    parser.add_argument("--example", action="store_true")
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--limit", type=int, default=0,
                        help="number of masks to try, zero for exhaustive search")
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("Use a nonnegative limit")
    if args.test:
        if not __debug__:
            raise RuntimeError("Run without -O for the certificate checks")
        self_test()
    elif args.example:
        print(json.dumps(example(), separators=(",", ":")))
    elif args.file:
        with open(args.file, encoding="utf-8") as f:
            p = Problem(**json.load(f))
        try:
            answer = p.search(limit=args.limit)
        except LimitReached:
            print("Unknown, mask limit reached")
            return 2
        if answer is None:
            print("No parameter works for this fixed base and move list")
            return 1
        print("Number of bits", len(answer))
        print("Masks", json.dumps([sorted(m) for m in answer]))
    else:
        parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
