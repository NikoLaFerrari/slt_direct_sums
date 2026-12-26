"""Independent checks for the three-position higher-rank construction.

Run with Python 3 and the standard library. The product checks use the
full selected table and count lines on the actual tuple labels.
"""

from collections import Counter
from itertools import combinations, product


def block(k):
    """First two entries are the slots. The last is the type and vertex."""
    assert k >= 2
    edges = set()
    for i in range(k):
        for j in range(k):
            x = i*k+j
            if i+1 == k:
                edges.update((x, i*k+h) for h in range(k))
            else:
                edges.update((x, i*k+h) for h in range(k) if h != j)
                edges.add((x, (k-1)*k+j))
            if i:
                edges.update((x, (i-1)*k+h) for h in range(k))
    assert len(edges) == k*k*(2*k-1)
    left = Counter(x for x, _ in edges)
    right = Counter(z for _, z in edges)
    assert all(left[x] == k if x < k else left[x] == 2*k for x in range(k*k))
    assert all(right[z] == 2*k-1 for z in range(k*k))
    return ({(x, b, z) for x, z in edges for b in range(k)},
            {(b, y, z+k*k) for y, z in edges for b in range(k)})


def ordinary():
    """The width-one, six-edge system of many_ds_products.pdf."""
    ends = ((0, 1), (0, 2), (1, 3), (2, 3), (1, 2), (1, 3))
    colors = ((0, 1, 2, 3), (0, 3, 4, 5), (1, 2, 5, 4))
    arm = {(x, 0, e, c) for c, ids in enumerate(colors)
           for e in ids for x in ends[e]}
    return arm, {(b, x, e+6, c) for x, b, e, c in arm}


def deleted(row, i):
    return row[:i]+row[i+1:]


def kernel(rows, positions, rank):
    table = {tuple(row[i] for i in positions) for row in rows}
    while table:
        n = len(table)
        for i in range(len(positions)):
            count = Counter(deleted(row, i) for row in table)
            table = {row for row in table if count[deleted(row, i)] > rank}
        if len(table) == n:
            break
    return table


def exact(rows, rank, d):
    coords = range(len(next(iter(rows))))
    assert any(kernel(rows, p, rank) for p in combinations(coords, d))
    assert not any(kernel(rows, p, rank) for p in combinations(coords, d+1))


def chain_check(k):
    left, right = block(k)
    rows = left | right
    assert len(rows) == 2*k**3*(2*k-1)
    exact(rows, k, 1)
    sizes = [set(Counter(deleted(r, i) for r in rows).values()) for i in range(3)]
    assert sizes == [{k, 2*k-1}, {k, 2*k-1}, {2*k}]
    print(f"k={k:2}, {len(rows):,} marginal rows, rank-{k} dimension 1")


def paired(k, ell):
    # For rank one append the ordinary color on the first side and
    # pair it with an independent ell-way choice on the second side.
    F = ordinary() if k == 1 else block(k)
    G = block(ell)
    for left, right in ((F[0], G[1]), (F[1], G[0])):
        for a, b in product(left, right):
            ordinary_part = tuple(zip(a[:3], b))
            if k == 1:
                for t in range(ell):
                    yield ordinary_part+((a[3], t),)
            else:
                yield ordinary_part


def product_check(k, ell):
    # Each tuple is distinct because the complete marginal rows and
    # the extra choice can be recovered, and the two types are disjoint.
    h = 3 + int(k == 1)
    minima = []
    for i in range(h):
        counts = Counter(deleted(row, i) for row in paired(k, ell))
        minima.append(min(counts.values()))
    s = 2*ell-1 if k == 1 else 2*k*ell-max(k, ell)
    assert min(minima) == s
    n = sum(counts.values())
    if k == 1:
        assert n == 48*ell**4*(2*ell-1)
    else:
        assert n == 2*k**3*ell**3*(2*k-1)*(2*ell-1)
    print(f"({k},{ell}), {n:,} joint rows, minimum lines {minima},"
          f" rank-{s-1} witness on {h} positions")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    exact(set.union(*ordinary()), 1, 2)
    for k in (2, 3, 4, 5, 8, 12):
        chain_check(k)
    for k, ell in ((2, 2), (2, 3), (3, 3), (3, 4), (1, 2), (1, 3), (1, 4)):
        product_check(k, ell)
