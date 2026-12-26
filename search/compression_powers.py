"""Checks for the finite lemmas of compression_powers.tex (standard Python 3)."""
from itertools import combinations, permutations, product
from math import comb

def submasks(x):
    y = x
    while y:
        yield y
        y = (y-1) & x
    yield 0


def cuts():
    count = excluded = forests = 0
    for m in range(1, 5):
        for n in range(1, 5):
            if m*n > 16:
                continue
            full = (1 << (m*n)) - 1
            L = [sum(1 << (i*n+j) for i in range(m) if a >> i & 1
                     for j in range(n)) for a in range(1 << m)]
            R = [sum(1 << (i*n+j) for j in range(n) if b >> j & 1
                     for i in range(m)) for b in range(1 << n)]
            tests = {}
            for s in range(1, m):
                for t in range(1, n):
                    xs = list(submasks((1 << m) - (1 << s)))[:-1]
                    ys = list(submasks((1 << n) - (1 << t)))[:-1]
                    tests[s,t] = [(L[x] & R[y], L[x] & ~R[y], R[y] & ~L[x],
                                  full & ~(L[x] | R[y])) for x in xs for y in ys]
            for A in range(full+1):
                row = sorted(((A & L[1 << i]).bit_count() for i in range(m)), reverse=True)
                col = sorted(((A & R[1 << j]).bit_count() for j in range(n)), reverse=True)
                for (s, t), ps in tests.items():
                    count += 1
                    seen = any(A & a and A & b and A & c and A & d for a, b, c, d in ps)
                    if not seen:
                        excluded += 1
                        assert row[s] <= t and col[t] <= s
                        if s == t == 1:
                            # Check acyclicity directly by deletion of leaves.
                            leaves = [L[1 << i] for i in range(m)] + [
                                R[1 << j] for j in range(n)]
                            rem = A
                            while rem:
                                hit = next(k for k in leaves if (rem & k).bit_count() == 1)
                                rem &= ~hit
                            forests += 1
    print(count, "threshold checks,", excluded, "forced omissions,", forests,
          "acyclic lists after all cuts separating the two defaults")


def binary():
    N = valid = 0
    subsets = range(16)
    pairs = [int(x) for x in subsets if x.bit_count() == 2]
    all_ranks = {}
    for family in range(1, 1 << 16):
        W = [x for x in subsets if family >> x & 1]
        sizes = [len({w & x for w in W}) for x in subsets]
        mask = sum(p << (j*4) for j, p in enumerate(pairs) if sizes[p] == 4)
        max_count = all_ranks.setdefault(mask, sum(
            all((x & p) != p or sizes[p] == 4 for p in pairs) for x in subsets))
        assert len(W) <= max_count
        N += 1
        if not mask:
            valid += 1
            assert len(W) <= 5
            assert max(x.bit_count() for x in subsets if sizes[x] == 1+x.bit_count()) == len(W)-1
            # It suffices to check adjacent diminishing returns.
            for S in subsets:
                for P in pairs:
                    if not P & S:
                        i = P & -P
                        assert sizes[S | i]+sizes[S | (P^i)] >= sizes[S | P]+sizes[S]
    print(N, "binary families, all", len(all_ranks), "unrestricted pair graphs,",
          valid, "families with all pair projections of size at most three")


def compressed_words():
    # Test every downset of the 3^3 box by enumerating the heights of
    # its three horizontal slices in each direction.
    triples = [t for t in product(range(4), repeat=3) if t[0] >= t[1] >= t[2]]
    shapes = single_tests = 0
    for heights in product(triples, repeat=3):
        if any(heights[i][j] < heights[i+1][j] for i in range(2) for j in range(3)):
            continue
        W = set((i, j, h) for i in range(3) for j in range(3)
                for h in range(heights[i][j]))
        shapes += 1
        for perm in permutations(range(3)):
            words = {tuple(x[t] for t in perm) for x in W}
            mass = [sum(x[i] == 2 and all(x[t] < 2 for t in range(3) if t != i)
                        for x in words) for i in range(3)]
            for support in range(1, 8):
                size = sum(sum((x[i] == 2) << i for i in range(3)) == support
                           for x in words)
                for j in range(3):
                    if support >> j & 1:
                        assert size * 2**(support.bit_count()-1) <= mass[j]
                        single_tests += 1
    assert shapes == 980
    print(shapes, "ternary downsets,", single_tests, "special-support bounds")


def affine():
    for t in range(1, 11):
        for r in range(1, 41):
            assert min(r, t) + 1 == max(1 + min(r, j) for j in range(1, t+1))
    for n in range(1, 51):
        assert 2**n + sum(2**(n-i) for i in range(1, n+1)) == 2**(n+1)-1
    for dimension in range(1, 16):
        # Endpoints of the exponent intervals for c=1/d.
        values = [dimension*h-comb(h, 2) for h in range(1, 2*dimension+4)]
        assert max(values) == dimension*(dimension+1)//2
    print("Capped linear profiles, convergent example and random graph exponents passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    cuts()
    binary()
    compressed_words()
    affine()
    print("All finite checks passed.")

