"""Independent finite tests for Joint widths and gaps in list compression.

Only the Python standard library is needed.  Run with assertions enabled.
All word tuples use zero-based letters.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random


@lru_cache(None)
def tables(a):
    """Ferrers diagrams indexed by area. Entry i is the length of row i."""
    out = [[] for _ in range(a*a+1)]
    for widths in combinations_with_replacement(range(a+1), a):
        out[sum(widths)].append(widths[::-1])
    return out


def pair_formula(h, v, r):
    return h**r + sum(h**(r-1-i) * v**i for i in range(r))


def extremal_words(h, v, r):
    yield from product(range(h), repeat=r)
    for i in range(r):
        for left in product(range(v), repeat=i):
            for right in product(range(h), repeat=r-i-1):
                yield left + (h,) + right


def triangles(a, m):
    """Optimize two sides exhaustively, then use the m most frequent pairs.

    In a diagram of the first two pairs, the completion count of (j,k)
    is the smaller of its two column heights.  Hence the best last side
    can be taken downward closed, including an initial part of a tie.
    """
    best = 0
    shapes = tables(a)[m]
    for i, x in enumerate(shapes):
        for y in shapes[:i+1]:
            weights = [min(u, v) for u in x for v in y]
            best = max(best, sum(sorted(weights, reverse=True)[:m]))
    return best


def check_cubes():
    count = 0
    for a in range(1, 8):
        largest = [triangles(a, m) for m in range(a*a+1)]
        for h in range(1, a+1):
            gaps = []
            for w in range(a*h*h, a**3+1):
                ok = largest[min(a*a, w//h)] >= w
                v, u = divmod(w-a*h*h, h)
                assert ok == (a != h+1 or u <= v*v), (a, h, w)
                if not ok:
                    gaps.append(w)
                count += 1
            if gaps:
                print(f'a={a}, h={h}, excluded cube widths {gaps}')
        if a >= 2:
            for v in range(a):
                assert largest[a*(a-1)+v] == pair_formula(a-1, v, 3)
    print(count, 'candidate cube widths tested by exhaustive side optimization')


def max_from_pairs(a, r, m):
    """Enumerate all r-partite graphs with ordered sides of area m.

    Represent allowed transversals by bit sets and intersect their masks.
    """
    words = list(product(range(a), repeat=r))
    pairs = list(combinations(range(r), 2))
    candidates = []
    for i, j in pairs:
        masks = []
        for widths in tables(a)[m]:
            mask = sum(1 << k for k, w in enumerate(words) if w[j] < widths[w[i]])
            masks.append(mask)
        candidates.append(masks)

    @lru_cache(None)
    def visit(k, remaining):
        if k == len(pairs):
            return remaining.bit_count()
        return max(visit(k+1, remaining & mask) for mask in candidates[k])

    answer = visit(0, (1 << len(words))-1)
    visit.cache_clear()
    return answer, len(tables(a)[m])**len(pairs)


def check_graphs():
    count = 0
    for h, r in [(2, 4), (2, 5), (3, 4), (4, 4)]:
        for v in range(h+1):
            opt, n = max_from_pairs(h+1, r, h*(h+1)+v)
            assert opt == pair_formula(h, v, r), (h, v, r, opt)
            count += n
    print(count, 'systems of pair tables tested in four and five positions')


def projection(words, S):
    return {tuple(w[j] for j in S) for w in words}


def check_examples():
    tested = 0
    for h, r in [(1, 6), (2, 7), (3, 6), (4, 5)]:
        for v in range(h+1):
            W = set(extremal_words(h, v, r))
            for s in range(1, r+1):
                target = set(extremal_words(h, v, s))
                assert len(target) == pair_formula(h, v, s)
                for S in combinations(range(r), s):
                    actual = projection(W, S)
                    # At v=0 a top letter can occur only in the first position.
                    if v == 0 and 0 not in S:
                        assert actual == set(product(range(h), repeat=s))
                    else:
                        assert actual == target
                    tested += 1
    print(tested, 'coordinate restrictions of the sharp examples')


def check_unoriented_pairs():
    """Verify the common-predecessor correction as a polynomial identity."""
    n = 5
    pairs = list(combinations(range(n), 2))
    count = 0
    for choices in product(range(3), repeat=len(pairs)):
        parents = [0]*n
        blanks = []
        for (i, j), action in zip(pairs, choices):
            if action == 0:
                blanks.append((i, j))
            elif action == 1:
                parents[j] |= 1 << i
            else:
                parents[i] |= 1 << j
        # Coefficients by number of vertices selected in the random set.
        sizes = [s.bit_count() for s in range(1 << n)]
        sums = [0]*(n+1)
        for mask, degree in enumerate(sizes):
            sources = sum(1 for i in range(n) if mask >> i & 1 and not mask & parents[i])
            sums[degree] += sources - sources*(sources-1)//2
        # Evaluation at a positive integer ratio is injective for these
        # coefficient bounds.
        b = 1024
        lhs = sum(c*b**k for k, c in enumerate(sums))
        rhs = b * sum((1+b)**(n-1-p.bit_count()) for p in parents)
        rhs -= b*b * sum((1+b)**(n-2-(parents[i] | parents[j]).bit_count())
                         for i, j in blanks)
        assert lhs == rhs
        count += 1
    print(count, 'partial orientations checked by an exact subset sum')


def weighted_extension():
    """Check padding and projection on all downsets of a small mixed box."""
    rng = Random(4581)
    sizes = (2, 3, 3)
    subsets = list(range(8))
    def positions(S):
        return [i for i in range(3) if S >> i & 1]
    count = 0
    for U in tables(3):
        for x in U:
            for V in tables(3):
                for y in V:
                    if not x[0] or not all(i >= j for i, j in zip(x, y)):
                        continue
                    words = {(i, j, k) for i, shape in enumerate((x, y))
                             for j in range(3) for k in range(shape[j])}
                    h = tuple(rng.randint(1, a) for a in sizes)
                    def weight(M):
                        return prod(h[i] for i in positions(M))
                    def capacity(S):
                        return len(projection(words, positions(S)))
                    values = [max(capacity(S)*weight(T ^ S)
                                  for S in subsets if S & T == S) for T in subsets]
                    for S in subsets:
                        for T in subsets:
                            if S & T == S:
                                assert values[S]*weight(T ^ S) <= values[T]
                            # Projection of the box-padded S witness to T.
                            assert capacity(S & T)*weight(T & ~S) <= values[T]
                    count += 1
    print(count, 'nonempty downsets of the mixed 2 by 3 by 3 box')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run this test without -O')
    check_cubes()
    check_graphs()
    check_examples()
    check_unoriented_pairs()
    weighted_extension()
    print('All checks passed.')
