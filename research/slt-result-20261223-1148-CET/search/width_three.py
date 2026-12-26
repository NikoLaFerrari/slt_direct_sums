"""Exact finite checks accompanying width_three.tex. Python standard library only.

These test local implications. They do not prove the unbounded graph theorem
or the compression obstruction, whose proofs are in the paper.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt

def bits(s):
    return sum(1 << v for v in s)


def subsets(mask):
    present = mask
    while present:
        yield present
        present = (present-1) & mask
    yield 0


def patterns():
    budgets = 0
    for b in range(1, 101):
        for a in range(1, b+1):
            for w in range(b, a*b+1):
                m = min(a, 1 + isqrt(w-1))
                n = (w+m-1)//m
                assert 1 <= m <= a and 1 <= n <= b
                assert 0 <= m*n-w < min(m, n)
                budgets += 1
    print(budgets, "integer widths and their grid sizes")

    patterns = candidates = 0
    for m in range(1, 7):
        for n in range(1, 7):
            if m*n > 30:
                continue
            cells = list(product(range(m), range(n)))
            tests = [[bits(i for i, (h, l) in enumerate(cells)
                           if ((h == u), (l == v)) == (s, t))
                      for s, t in product(range(2), repeat=2)] for u, v in cells]
            for k in range(min(m, n)):
                patterns += comb(len(cells), k)
                # A candidate larger by one must pass the no-four-image
                # test at k different positions to obstruct some choice
                # of k deletions. Larger candidates contain such a subset.
                if k:
                    for omitted in combinations(range(len(cells)), k-1):
                        mask = (1 << len(cells)) - 1 - bits(omitted)
                        could_delete = sum(any(not (mask & t) for t in groups)
                                           for groups in tests)
                        assert could_delete < k
                        candidates += 1
            for i, groups in enumerate(tests):
                # Deleting one entry gives a three-corner image.
                assert groups[3] == 1 << i
    print(patterns, "patterns covered by", candidates, "oversized-set tests")


def corners():
    # The affine coloring (i,j),(k,l) -> ik+j+l modulo 2 gives the
    # small case of the three-corner separation for equal palettes.
    v = list(product(range(2), repeat=2))
    color = [[(i*k+j+l) % 2 for k, l in v] for i, j in v]
    rect = [bits(4*i+j for i in rows for j in cols)
            for rows in combinations(range(4), 2)
            for cols in combinations(range(4), 2)]
    mask = bits(4*i+j for i, j in product(range(4), repeat=2) if color[i][j])
    assert all(0 < (mask & r).bit_count() < 4 for r in rect)
    assert all(any((m & r).bit_count() != 2 for r in rect)
               for m in range(1 << 16))
    print("K4 x K4, no monochromatic rectangle in the affine coloring,")
    print("all 65536 two-colorings have three equal corners")


def functional_lists():
    # Enumerate sets of 4-bit words. Each of the six pair lists must
    # be functional in at least one direction, which may vary by pair.
    words = list(product(range(2), repeat=4))
    funcs = []
    for i, j in combinations(range(4), 2):
        options = [bits(a for a, w in enumerate(words) if f[w[x]] == w[y])
                   for x, y in ((i, j), (j, i))
                   for f in product(range(2), repeat=2)]
        funcs.append(options)
    accepted = Counter()
    for mask in range(1 << len(words)):
        if all(any(mask & fn == mask for fn in options) for options in funcs):
            accepted[mask.bit_count()] += 1
            assert mask.bit_count() <= 2
    assert accepted == {0: 1, 1: 16, 2: 120}
    print("65536 word families, functional pair constraints accepted", dict(accepted))


def masks():
    eigen = supports = 0
    for n in range(1, 6):
        V = range(n)
        all_bits = (1 << n)-1
        edges = [bits(e) for e in combinations(V, 2)]
        # Enough to compare every column of the linear operator by
        # translation invariance. Rows correspond to inputs 0..2^n-1.
        for graph in range(1 << len(edges)):
            E = [e for i, e in enumerate(edges) if graph >> i & 1]
            indep = [s for s in range(1 << n) if all(s & e != e for e in E)]
            chosen, kernel = Counter(), Counter()
            for marks in range(1 << n):
                rejected = 0
                for e in E:
                    if marks & e == e:
                        rejected |= e
                I = marks & ~rejected
                chosen[I] += 1
                for flip in subsets(I):
                    kernel[flip] += 1 << (n - I.bit_count())
            assert set(chosen) == set(indep) == set(kernel)
            assert sum(kernel.values()) == 1 << (2*n)
            # Direct integral Walsh transform by butterfly sums.
            values = [kernel[u] for u in range(1 << n)]
            for i in V:
                for u in range(1 << n):
                    if u >> i & 1:
                        v = u ^ (1 << i)
                        values[v], values[u] = values[v]+values[u], values[v]-values[u]
            for u, value in enumerate(values):
                assert value == (1 << n) * sum(c for I, c in chosen.items() if not (I & u))
                eigen += 1
            if n > 3:
                continue
            for family in range(1 << (1 << n)):
                A = [x for x in range(1 << n) if family >> x & 1]
                for x in range(1 << n):
                    reached = any(kernel[x ^ y] > 0 for y in A)
                    agreement = any(all(((x ^ y) & e) != e for e in E) for y in A)
                    assert reached == agreement
                    for J in indep:
                        C = all_bits ^ J
                        if any((x & C) == (y & C) for y in A):
                            assert reached
                        supports += 1
    print(eigen, "exact Walsh eigenvalues and", supports, "support implications")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    patterns()
    corners()
    functional_lists()
    masks()
    print("All finite checks passed.")
