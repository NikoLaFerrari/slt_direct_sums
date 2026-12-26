"""Classify parity-free pseudocubes below three times the binary minimum.

This is the optional second check of parity_size.tex. Place parity_size.py
in the same directory. Runs on Python 3.10+ without external libraries.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from parity_size import lines, blocks, pair_key, even_dimension, example


def bits(z):
    while z:
        low = z & -z
        yield low.bit_length() - 1
        z ^= low


def reduce_row(v, pivots):
    while v and v.bit_length() in pivots:
        v ^= pivots[v.bit_length()]
    return v


def echelon(equations):
    pivots = {}
    for equation in equations:
        v = reduce_row(equation, pivots)
        if v:
            pivots[v.bit_length()] = v
    return pivots


def long_lines(parts):
    """Record a multiset of block indices for each line of length at least three."""
    word = [w for part in parts for w in part]
    owner = [i for i, part in enumerate(parts) for w in part]
    return tuple(sorted({tuple(sorted(owner[i] for i in line))
                         for line in lines(word) if len(line) > 2}))


def equation(line):
    v = 0
    for i in line:
        v ^= 1 << i
    return v


@lru_cache(maxsize=2048)
def layers(sizes, long):
    """A union of blocks fails iff one of the long lines has one selected cell."""
    tests = [(sum(1 << i for i in set(line)),
              sum(1 << i for i in line if line.count(i) == 1)) for line in long]
    valid = {}
    for v in range(1, 1 << len(sizes)):
        if all(not v & single or (v & all_ids).bit_count() != 1
               for all_ids, single in tests):
            valid[v] = sum(sizes[i] for i in bits(v))
    return valid


def cheap_subsets(sizes, budget, start=0, prefix=0):
    """All subsets of total weight strictly below the budget."""
    yield prefix
    for i in range(start, len(sizes)):
        if sizes[i] < budget:
            yield from cheap_subsets(sizes, budget-sizes[i], i+1, prefix | (1 << i))


def extensions(sizes, candidates, width, limit):
    """Multisets of layers covering every block at least twice."""
    full = (1 << len(sizes)) - 1
    order = sorted(candidates, key=lambda a: (candidates[a], a))
    if width == 3:
        # The third layer contains exactly the symmetric difference and
        # any subset of the intersection affordable as triple coverage.
        extra = tuple(cheap_subsets(sizes, limit-2*sum(sizes)))
        for j, a in enumerate(order):
            if 3*candidates[a] >= limit:
                break
            for b in order[j:]:
                if candidates[a] + 2*candidates[b] >= limit:
                    break
                if a | b != full:
                    continue
                for e in extra:
                    if e & ~(a & b):
                        continue
                    c = (a ^ b) | e
                    if c in candidates and (candidates[c], c) >= (candidates[b], b):
                        yield a, b, c
        return

    def choose(path, start, room, once, twice):
        left = width - len(path)
        if not left:
            if twice == full:
                yield path
            return
        if left == 1 and once != full:
            return
        need = full ^ twice if left == 1 else full ^ once if left == 2 else 0
        for j in range(start, len(order)):
            v = order[j]
            if left*candidates[v] >= room:
                break
            if not need & ~v:
                yield from choose(path+(v,), j, room-candidates[v], once | v,
                                  twice | (once & v))

    yield from choose((), 0, limit, 0, 0)


@lru_cache(maxsize=4096)
def forces_even(sizes, long, slack):
    """Test linear maps that use the known binary boxes of a proper prefix."""
    m = len(sizes)
    full = (1 << m) - 1
    boxes = sum(1 << i for i, n in enumerate(sizes) if n >= 2*slack)
    if not boxes:
        return False

    # Variable (i,j) at bit m*i+j sends box j to output block i.
    # Each column must have zero parity on all old lines.
    def equations():
        for j in bits(boxes):
            for line in long:
                yield sum(1 << (m*i+j) for i in bits(equation(line)))
        # Every output must be supported where the corresponding block occurs.
        for h in layers(sizes, long):
            for i in bits(full ^ h):
                yield (h & boxes) << (m*i)

    pivots = echelon(equations())
    if len(pivots) == m * boxes.bit_count():
        return False

    # At any actually occurring h all admissible linear maps must give zero.
    possible = 0
    for h in layers(sizes, long):
        if all(not reduce_row((h & boxes) << (m*i), pivots) for i in bits(h)):
            possible |= h
    return possible != full


def normal43(rows):
    """Frequencies determine the labels. Only the order of the four axes remains."""
    maps = [Counter(w[i] for w in rows) for i in range(4)]
    converted = [tuple((8, 17, 18).index(maps[i][x]) for i, x in enumerate(w))
                 for w in rows]
    return min(tuple(sorted(tuple(w[i] for i in p) for w in converted))
               for p in permutations(range(4)))


def inflate(rows, axis, centre):
    """Replace one ternary position by two positions meeting on three paths."""
    left, right = sorted({0, 1, 2} - {centre})
    pairs = {centre: [(0, 0)], left: [(0, 1), (1, 1), (1, 0)],
             right: [(0, 2), (2, 2), (2, 0)]}
    return tuple(w[:axis] + p + w[axis+1:] for w in rows for p in pairs[w[axis]])


def report(rows, shape43):
    r, n = len(rows[0]), len(rows)
    widths = [Counter(w[j] for w in rows) for j in range(r)]
    if not all(len(w) == 3 for w in widths):
        raise AssertionError(("nonternary exception", rows))
    if (r, n) not in {(4, 43), (4, 46), (5, 93), (5, 95)}:
        raise AssertionError(("unlisted size", rows))
    if n == 43 and normal43(rows) != shape43:
        raise AssertionError(("different minimizer", rows))
    if any(max(w.values()) > {43: 18, 46: 20, 93: 43, 95: 43}[n] for w in widths):
        raise AssertionError(("large level", rows))
    if even_dimension(rows) != 0:
        raise AssertionError("independent parity test disagrees")


def search():
    shape43 = normal43(example())
    counts = defaultdict(Counter)
    exceptions = Counter()
    pairs = set()

    def visit(rows, q):
        r = len(rows[0])
        c = counts[r]
        c['generated'] += 1
        if any(len({(w[i], w[-1]) for w in rows}) < 8 for i in range(r-1)):
            return
        if r == 2:
            key = pair_key(rows, q)
            if key in pairs:
                return
            pairs.add(key)
        c['tested'] += 1
        parts = blocks(rows)
        sizes = tuple(map(len, parts))
        long = long_lines(parts)

        if len(echelon(map(equation, long))) == len(parts):
            report(rows, shape43)
            exceptions[r, len(rows)] += 1
        # From here on only proper extensions are at issue.
        if any(all(line.count(i) != 1 for line in long) for i in range(len(parts))):
            return
        if r == 2 and len(parts) == 4 and long == ((0, 1, 2, 3),):
            return
        c['prefix'] += 1
        if r >= 4 and forces_even(sizes, long, (3 << r)-len(rows)):
            return
        c['expanded'] += 1
        candidates = layers(sizes, long)
        for width in range(3, q+1):
            for labels in extensions(sizes, candidates, width, 3 << (r+1)):
                visit(tuple(w+(k,) for k, h in enumerate(labels)
                            for i in bits(h) for w in parts[i]), width)

    for q in range(3, 6):
        visit(tuple((a,) for a in range(q)), q)

    produced = set(exceptions)
    for i in range(4):
        for v in range(3):
            larger = inflate(example(), i, v)
            if len(larger) < 96:
                report(larger, shape43)
                produced.add((5, len(larger)))
    if produced != {(4, 43), (4, 46), (5, 93), (5, 95)}:
        raise AssertionError("missing example")
    print(" r   generated    tested    prefix    expanded")
    for r, count in sorted(counts.items()):
        print(f"{r:2}  {count['generated']:10} {count['tested']:9}"
              f" {count['prefix']:9} {count['expanded']:11}")
    print("Exceptions in the direct search", sorted(exceptions.items()))
    print("All attainable sizes after removing binary positions", sorted(produced))


if __name__ == "__main__":
    search()
