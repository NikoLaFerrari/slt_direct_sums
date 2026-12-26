"""Exact line counts for the higher-rank multi-factor construction.

This does not enumerate the enormous product. It partitions the joint
rows into disjoint Cartesian products of marginal status classes, counts
completion multiplicities within each class, and then sums the counts.
"""

from collections import Counter
from itertools import product, permutations, combinations
from math import prod
from rank_blocks import exact, deleted


def graph(k):
    # Prepend a complete pair of layers to D_k.
    assert k >= 2
    adj = {z: set() for z in range(k*(k+1))}
    for x in range(k*(k+1)):
        i, j = divmod(x, k)
        if i:
            for z in range((i-1)*k, i*k):
                adj[z].add(x)
        if i in (0, k):
            for z in range(i*k, (i+1)*k):
                adj[z].add(x)
        else:
            for h in range(k):
                adj[(k if h == j else i)*k+h].add(x)
    return adj


def tables(k, r):
    # A tag order and a slot order, both zero-based.
    adj = graph(k)
    blank = tuple(("b", j) for j in range(k))
    roots = tuple(("z", j) for j in range(k))
    m = 2*r-1
    out = {(-1, -1): set(product(blank, repeat=m))}
    for p in range(r):
        axes = [blank]*m
        axes[p] = roots
        out[p, -1] = set(product(*axes))
        for q in range(r-1):
            pairs = set()
            axes = [blank]*m
            for z, xs in adj.items():
                tag = ("z", z) if z < k else ("e", z, q)
                for x in xs:
                    if x < k:
                        continue
                    axes[p] = [tag]
                    axes[r+q] = [("x", p, x)]
                    pairs.update(product(*axes))
            out[p, q] = pairs
    assert sum(map(len, out.values())) == len(set.union(*out.values()))
    exact(set.union(*out.values()), k, 1)
    return out


def patterns(r):
    for n in (r-1, r):
        for owners in combinations(range(r), n):
            for tags in permutations(range(r), n):
                tag = dict(zip(owners, tags))
                for nslots in range(min(n, r-1)+1):
                    for users in combinations(owners, nslots):
                        for slots in permutations(range(r-1), nslots):
                            slot = dict(zip(users, slots))
                            yield tuple((tag.get(j, -1), slot.get(j, -1)) for j in range(r))


def counts(groups, i):
    # For every observed deletion record and every possible new status,
    # retain the number of completions. Group identical vectors.
    mult = {s: Counter(deleted(w, i) for w in rows) for s, rows in groups.items()}
    return {s: [dict(zip(groups, v)) for v in {
                    tuple(c[u] for c in mult.values()) for u in records}]
            for s, records in mult.items()}


def check(*ks):
    r = len(ks)
    old = {k: tables(k, r) for k in set(ks)}
    patterns_r = list(patterns(r))
    m = 2*r-1
    n = sum(prod(len(old[k][s]) for s, k in zip(p, ks)) for p in patterns_r)
    mins = []
    for i in range(m):
        ways = {k: counts(old[k], i) for k in set(ks)}
        best = n+1
        for p in patterns_r:
            choices = [ways[k][s] for k, s in zip(ks, p)]
            for vecs in product(*choices):
                size = sum(prod(c[t] for c, t in zip(vecs, w)) for w in patterns_r)
                best = min(best, size)
        mins.append(best)
    K = prod(ks)
    assert min(mins) >= 2*K-K//min(ks)
    print(f"{ks}, {n:,} joint rows, {m} positions, minimum lines {mins}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check(2, 2)
    check(2, 3)
    check(2, 2, 2)
    check(3, 3, 3)
