"""Small binary checks for a trace with three arbitrary tag inputs.

All sets of binary words on t bits are represented by 2**t-bit masks.
This verifier tries every mask. For each pair/triple it tabulates the
union of all minimum-degree-two subsets that do not shatter that projection.
No SAT solver or external library is needed.
"""

from collections import Counter
from itertools import combinations


def words(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def cube(t):
    return [sum(1 << (x ^ (1 << i)) for i in range(t)) for x in range(1 << t)]


def patterns(t, r):
    masks = []
    for group in combinations(range(t), r):
        keep = sum(1 << i for i in group)
        masks.append(tuple(sum(1 << x for x in range(1 << t) if x & keep == y)
                           for y in range(1 << t) if y & ~keep == 0))
    return masks


def shattered(s, tests):
    return sum(1 << j for j, blocks in enumerate(tests) if all(s & f for f in blocks))


def check_planes():
    t = 4
    neighbors = cube(t)
    pairs, triples = (patterns(t, r) for r in (2, 3))
    total = 1 << (1 << t)
    face_sets = {f for blocks in patterns(t, 1) for f in blocks}
    allowed = [0] * total
    scores = [0] * total
    counts = Counter()
    for u in range(1, total):
        if all((u & neighbors[x]).bit_count() >= 2 for x in words(u)):
            allowed[u] = u
            scores[u] = shattered(u, pairs) | (shattered(u, triples) << len(pairs))
    # Take the subset union for each omitted shattering condition by
    # dynamic programming. Each entry is itself a set of binary words.
    avoid = []
    for j in range(len(pairs) + len(triples)):
        v = [0 if s >> j & 1 else a for a, s in zip(allowed, scores)]
        for x in range(1 << t):
            h = 1 << x
            for i in range(h, total, 2*h):
                for a in range(i, i+h):
                    v[a] |= v[a-h]
        avoid.append(v)
    survivors = set()
    for u in range(1, total):
        if not allowed[u] or u == total - 1:
            continue
        nt = (scores[u] >> len(pairs)).bit_count()
        counts["degree and dimension"] += 1
        if nt > 1:
            continue
        counts["at most one triple"] += 1
        degree = {x: (u & neighbors[x]).bit_count() for x in words(u)}
        if any(degree[x] <= (2 if j < len(pairs) else 3) and not (v[u] >> x & 1)
               for x in degree for j, v in enumerate(avoid)):
            continue
        survivors.add(u)
    assert survivors == face_sets
    print("Nonempty supports", total-1, dict(counts), "surviving faces", len(survivors))


def check_face():
    t = 3
    neighbors = cube(t)
    pairs = patterns(t, 2)
    full = (1 << (1 << t)) - 1
    layers = []
    for s in range(1, full+1):
        if any((s & neighbors[x]).bit_count() < 2 for x in words(s)):
            continue
        score = shattered(s, pairs)
        boundary = sum(1 << x for x in words(s) if (s & neighbors[x]).bit_count() == 2)
        assert score
        for j, blocks in enumerate(pairs):
            for f in blocks:
                if (f & s).bit_count() == 1:
                    # Each block is a bit edge. If one endpoint is missing,
                    # its other endpoint, when present, forces shattering.
                    assert score >> j & 1
        layers.append((s, score, boundary))
    # Each nonempty layer shatters a pair. With pairwise disjoint lists
    # there can be at most three incident layers.
    viable = []
    for n in range(1, 4):
        for star in combinations(layers, n):
            if any(j & k for (_, j, _), (_, k, _) in combinations(star, 2)):
                continue
            if all(any(t & (1 << x) for t, _, _ in star if t != s)
                   for s, _, boundary in star for x in words(boundary)):
                viable.append(star)
    assert viable == [((full, 7, 0),)]
    print("Three-bit layers", len(layers), "viable disjoint lists", len(viable))


if __name__ == "__main__":
    check_planes()
    check_face()
