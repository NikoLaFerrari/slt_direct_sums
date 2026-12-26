"""Verify the factor-four bound for a superadditive DS product witness.

From the project directory (C++20 and Python 3.10+):
  c++ -O3 -std=c++20 search/volume_four.cpp -o /tmp/volume_four
  python search/volume_four.py /tmp/volume_four

The program generates the pair representatives here, streams the triple and
table search from C++, and checks the parity lifts over GF(2) here. No input
files of tables or proof certificates are needed. Keep parity_size.py and
parity_spectrum.py in the same directory.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations, groupby, permutations, product
from operator import or_
from pathlib import Path
import subprocess

from parity_size import blocks, lines
from parity_spectrum import (bits, cheap_subsets, echelon, equation, layers,
                             long_lines, reduce_row)


def graphs(m, n):
    """Cover the pair graphs up to independent label permutations.

    Use a lexicographic minimum of rows ordered by (degree, mask).
    Columns that agree so far must put a new one in the lower bit first.
    """
    choices = {k: [r for r in range(1 << n) if r.bit_count() == k]
               for k in range(2, n+1)}

    def rows(prefix, columns, total, minimum):
        left = m - len(prefix)
        needs = [max(0, 2-v.bit_count()) for v in columns]
        if max(needs) > left or total + sum(needs) > 15:
            return
        if not left:
            yield prefix
            return
        required = sum(1 << j for j, v in enumerate(needs) if v == left)
        ties = sum(1 << j for j in range(n-1) if columns[j] == columns[j+1])
        for k in range(minimum, min(n, (15-total)//left)+1):
            for r in choices[k]:
                if prefix and k == minimum and r < prefix[-1]:
                    continue
                if required & ~r or ties & (r >> 1) & ~r:
                    continue
                nxt = tuple(2*v + ((r >> j) & 1) for j, v in enumerate(columns))
                yield from rows(prefix+(r,), nxt, total+k, k)

    def column_key(a):
        return tuple(sorted(sum(((r >> j) & 1) << i for i, r in enumerate(a))
                            for j in range(n)))

    seen = set()
    for a in rows((), (0,)*n, 0, 2):
        if column_key(a) in seen:
            continue
        groups = [tuple(g) for k, g in groupby(a, int.bit_count)]
        for p in product(*(permutations(g) for g in groups)):
            seen.add(column_key(sum(p, ())))
        yield a


def viable(a, n):
    """Cheap consequences of the pair rank bound and the four-label table."""
    points = tuple((i, j) for i, r in enumerate(a) for j in bits(r))
    for side, q in enumerate((len(a), n)):
        if q == 4:
            neighbors = [{t[1-side] for t in points if t[side] == i} for i in range(q)]
            if any(not x & y for x, y in combinations(neighbors, 2)):
                return False
    pairs = [set(), set()]
    for group in blocks(points):
        vertices = [{w[i] for w in group} for i in (0, 1)]
        if len(group) >= sum(map(len, vertices)):  # a connected graph with a cycle
            return False
        for i, q in enumerate((len(a), n)):
            part = frozenset(vertices[i])
            if len(part) > q-2:
                return False
            if q == 4 and len(part) == 2:
                if any(v != part and v & part for v in pairs[i]):
                    return False
                pairs[i].add(part)
    return True


def graph_input():
    raw = Counter()
    kept = Counter()
    rows = []
    for m in range(4, 8):
        for n in range(m, 8):
            for a in graphs(m, n):
                k = sum(x.bit_count() for x in a)
                raw[k] += 1
                if viable(a, n):
                    if k < 10:
                        raise ValueError(("small graph", a))
                    kept[k] += 1
                    rows.append(" ".join(map(str, (m, n)+a)) + "\n")
    print("Pair counts by number of edges", sorted(raw.items()), flush=True)
    print("Retained", sorted(kept.items()), flush=True)
    return "".join(rows)


def maximal_nonboxes(sizes):
    """Unmarked blocks carry boxes. A larger marked set weakens the test."""
    limit = 2*(32-sum(sizes))
    for mask in cheap_subsets(sizes, limit):
        room = limit-sum(sizes[j] for j in bits(mask))
        if all(mask >> j & 1 or cost >= room for j, cost in enumerate(sizes)):
            yield mask


def ordinary_lift(sizes, long, boxes, possible):
    """First try the smaller map with values supported on the original layer."""
    m = len(sizes)
    full = (1 << m)-1

    def equations():
        for line in long:
            pattern = sum(1 << (i*m) for i in bits(equation(line)))
            for j in bits(boxes):
                yield pattern << j
        for h in possible:
            for i in bits(full ^ h):
                yield (h & boxes) << (i*m)

    pivots = echelon(equations())
    if len(pivots) == m * boxes.bit_count():
        return False
    allowed = 0
    for h in possible:
        if all(not reduce_row((h & boxes) << (i*m), pivots) for i in bits(h)):
            allowed |= h
    return allowed != full


@lru_cache(maxsize=4096)
def remaining(sizes, long):
    possible = tuple(layers(sizes, long))
    full = (1 << len(sizes))-1
    return tuple(full ^ bad for bad in maximal_nonboxes(sizes)
                 if not ordinary_lift(sizes, long, full ^ bad, possible))


def orthogonal(indices, pivots):
    """Basis of the kernel on the indicated coordinates, with highest-bit pivots."""
    for i in indices:
        if i+1 not in pivots:
            v = 1 << i
            for j in sorted(pivots):
                if (pivots[j] & v).bit_count() % 2:
                    v |= 1 << (j-1)
            yield v


def support(parts, table):
    """For each projected marginal word, list the blocks supplying it."""
    out = [defaultdict(int), defaultdict(int)]
    for j, cells in enumerate(parts):
        for w in cells:
            for s in (0, 1):
                f = tuple(table[2*i+s][t] for i, t in enumerate(w))
                out[s][f] |= 1 << j
    return out


def product_lift(parts, table, boxes, possible):
    """A row of the map may use any joint cell supplied by the two projections."""
    # Keep independent coordinates on the subspace spanned by box incidences.
    m = len(parts)
    basis = echelon(h & boxes for h in possible)
    boxes = sum(1 << (k-1) for k in basis)
    idx = tuple(bits(boxes))
    first, second = support(parts, table)
    absent = {a: echelon(h & boxes for h in possible if not h & a)
              for a in set(first.values()) | set(second.values())}

    @lru_cache(None)
    def row_space(a, b):
        # The output must vanish whenever this first OR second word is absent.
        restrictions = echelon((*absent[a].values(), *absent[b].values()))
        return tuple(orthogonal(idx, restrictions))

    # Each allowed row is a linear combination of its basis vectors.
    # Bit numbers in the equations now refer to the scalar coefficients.
    equations = defaultdict(int)
    variables = []
    entries = []
    for f, a in first.items():
        for g, b in second.items():
            choices = row_space(a, b)
            if not choices:
                continue
            cell = tuple(zip(f, g))
            entries.append((len(variables), choices))
            for v in choices:
                variable = 1 << len(variables)
                variables.append(v)
                for i in range(3):
                    line = cell[:i] + cell[i+1:]
                    for j in bits(v):
                        equations[i, line, j] ^= variable

    # Every row of every admissible map must vanish at every occurring layer.
    pivots = echelon(equations.values())
    constraints = set()
    for u in orthogonal(range(len(variables)), pivots):
        for start, choices in entries:
            value = 0
            for j, row in enumerate(choices, start):
                if u >> j & 1:
                    value ^= row
            if value:
                constraints.add(value)
    tests = tuple(echelon(constraints).values())
    allowed = 0
    for h in possible:
        if all((h & v).bit_count() % 2 == 0 for v in tests):
            allowed |= h
    return allowed != (1 << m)-1

def equivalent_key(points, table):
    """Use only explicit relabelings. Finding every equivalence is unnecessary."""
    def encode(i, s):
        labels = table[2*i+s]
        frequency = Counter(labels[t[i]] for t in points)
        order = sorted(frequency, key=lambda a: (frequency[a], a))
        return [order.index(x) for x in labels]

    names = [[encode(i, s) for s in (0, 1)] for i in range(3)]
    def key(s, p):
        return tuple(sorted(tuple((names[i][s][t[i]], names[i][1-s][t[i]])
                                  for i in p) for t in points))
    return min(key(s, p) for s in (0, 1) for p in permutations(range(3)))


def verify(stream, repeat=False):
    totals = Counter()
    seen = set()
    points = ()
    finished = False
    for line in stream:
        kind, *data = line.split()
        if finished:
            raise ValueError("unexpected data after END")
        if kind == "T":
            totals["projections"] += 1
            points = tuple(tuple(map(int, x)) for x in data)
            if not (20 <= len(points) < 32 and len(set(points)) == len(points)
                    and all(len(row) >= 2 for row in lines(points))):
                raise ValueError(("bad triple", points))
            parts = blocks(points)
            sizes = tuple(map(len, parts))
            long = long_lines(parts)
            cases = remaining(sizes, long)
            if cases:
                totals["product projections"] += 1
                possible = tuple(layers(sizes, long))
        elif kind == "A" and points:
            totals["assignments"] += 1
            if not cases:
                continue
            totals["product assignments"] += 1
            if not repeat:
                key = equivalent_key(points, data)
                if key in seen:
                    continue
                seen.add(key)
            totals["tested assignments"] += 1
            for boxes in cases:
                totals["product systems"] += 1
                if not product_lift(parts, data, boxes, possible):
                    raise ValueError(("unresolved", points, data, boxes))
        elif kind == "END":
            if (not points or tuple(map(int, data)) !=
                    (totals["projections"], totals["assignments"])):
                raise ValueError("inconsistent totals")
            finished = True
        else:
            raise ValueError(line)
    if not finished:
        raise ValueError("missing END")
    print(dict(totals), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--repeat", action="store_true",
                        help="also check lifts for equivalent assignments")
    args = parser.parse_args()
    pairs = graph_input()
    with subprocess.Popen([str(args.executable.resolve())], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as worker:
        worker.stdin.write(pairs)
        worker.stdin.close()
        verify(worker.stdout, args.repeat)
        if worker.wait():
            raise SystemExit("C++ enumeration failed")
    print("No surviving assignment.")


if __name__ == "__main__":
    main()

