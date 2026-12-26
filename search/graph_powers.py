"""Finite checks for Graph dimension of powers. Python 3.10+ standard library.

The test at seven positions is an exhaustive proof step only for the small
three-factor result. The asymptotic arguments in the paper are analytic.
"""

from itertools import combinations, permutations, product
from math import log, log2


def forests(m, limit):
    """The root paths of every labeled parent forest with <= limit edges."""
    for h in range(limit + 1):
        for nodes in combinations(range(m), h):
            for parents in product(range(m), repeat=h):
                parent = dict(zip(nodes, parents))
                paths = []
                for i in range(m):
                    x = i
                    path = 1 << x
                    while x in parent:
                        x = parent[x]
                        if path & (1 << x):
                            break  # a directed cycle
                        path |= 1 << x
                    else:
                        paths.append(path)
                        continue
                    break
                else:
                    yield tuple(sorted(paths))


def representatives(trees, m):
    """Only the first factor may be relabeled in isolation."""
    seen = set()
    for paths in trees:
        if paths not in seen:
            yield paths
            for order in permutations(range(m)):
                renamed = tuple(sorted(sum(1 << j for i, j in enumerate(order)
                                           if e & (1 << i)) for e in paths))
                seen.add(renamed)
    assert seen == set(trees)


def independent(m, family):
    """The family has VC dimension at most one."""
    assert 0 in family
    for i, j in combinations(range(m), 2):
        mask = (1 << i) | (1 << j)
        if len({x & mask for x in family}) == 4:
            return False
    return True


def unions(families):
    result = {0}
    for family in families:
        result = {a | b for a in result for b in family}
    return result


def examples():
    # The first and last examples can also be implemented by the star class.
    examples = [
        (3, [(0, 1, 2, 4), (0, 1, 6)]),
        (5, [(0, 1, 2, 4, 8, 16), (0, 17, 2, 4, 8), (0, 1, 10, 4, 16)]),
        (6, [(0, 1, 3, 4, 16, 24, 33),
             (0, 1, 2, 4, 8, 20, 34),
             (0, 8, 10, 12, 16, 32, 33)]),
    ]
    for m, families in examples:
        assert all(independent(m, f) for f in families)
        assert unions(families) == set(range(1 << m))
        print(f"{len(families)} factors cover all {1 << m} patterns on {m} points")
    # Every family in the six-point example is a union of branches of depth
    # at most two with disjoint supports. A two-point set must extend a root.
    for family in examples[-1][1]:
        roots = {v for v in family if v.bit_count() == 1}
        leaves = [v for v in family if v.bit_count() == 2]
        assert len(roots) + len(leaves) + 1 == len(family)
        assert all(sum(bool(v & w) for w in roots) == 1 for v in leaves)
        assert len({v & ~sum(roots) for v in leaves}) == len(leaves)


def pairs():
    trees = list(forests(4, 4))
    assert len(trees) == len(set(trees)) == 125
    for a, b in product(trees, repeat=2):
        assert len(unions([(0,) + a, (0,) + b])) < 16
    print("Pairs on four positions checked independently", len(trees)**2)


def extensions(m, trees):
    """result[S][U] encodes forests with a path P such that U <= P <= S.

    The inclusion order is the subset order on masks. Only U contained in S
    is queried. The empty path is available in every forest.
    """
    exact = [0] * (1 << m)
    exact[0] = (1 << len(trees)) - 1
    for i, tree in enumerate(trees):
        for pattern in tree:
            exact[pattern] |= 1 << i
    result = []
    for target in range(1 << m):
        row = {}
        # Compute in decreasing order, since U can be extended by one bit.
        for need in range(target, -1, -1):
            if need & target != need:
                continue
            bits = exact[need]
            extra = target ^ need
            while extra:
                bit = extra & -extra
                bits |= row[need | bit]
                extra -= bit
            row[need] = bits
        result.append(row)
    return result


def triples():
    m = 7
    # A target avoiding this factor's roots must be realized by two factors.
    trees = list(forests(m, 3))
    assert len(trees) == len(set(trees)) == 7638
    assert all(independent(m, (0,) + tree) for tree in trees)
    first = list(representatives(trees, m))
    assert len(first) == 12
    possible = extensions(m, trees)
    full = (1 << len(trees)) - 1
    targets = sorted(range(1 << m), key=int.bit_count, reverse=True)
    total = smallest = 0
    for left, middle in product(first, trees):
        candidates = full
        both = unions([(0,) + left, (0,) + middle])
        patterns = sorted(both, key=int.bit_count, reverse=True)
        for target in targets:
            compatible = 0
            row = possible[target]
            for pattern in patterns:
                if pattern & target == pattern:
                    compatible |= row[target ^ pattern]
                    if compatible & candidates == candidates:
                        break
            candidates &= compatible
            if candidates == 0:
                smallest = max(smallest, m - target.bit_count())
                break
        assert candidates == 0, (left, middle, trees[(candidates & -candidates).bit_length()-1])
        total += 1
    assert total == 91656 and smallest <= 2
    print("Triples on seven positions excluded", len(first), "first shapes,",
          total, "pairs with all", len(trees), "third choices. Used targets of size >=", m-smallest)


def numerical_checks():
    # Exact overlap ratio formula for low and high targets, and the
    # curvature inequality for a proper overlap in the middle regime.
    checks = 0
    for g in range(2, 151):
        for h in range(1, g):
            t = h / g
            w = min(t, 1-t)
            for q, density in ((0.25, 0.125), (0.75, 0.875)):
                neg = (1-q)**(-t)
                pos = 1 + ((1-q)/q)**2 * (neg - 1)
                exponent = (1-density)*log2(neg) + density*log2(pos)
                assert exponent <= 0.85*t
                checks += 1
            epsilon = 1 / (10000*g*(1+log(g)))
            for u in (t - 1e-4*w, t, t + 1e-4*w):
                z = 2**(1-u) - 1
                gain = (1-z)*log2(1+z) + z*log2(z)
                assert gain <= -u*(1-u)/8
                for density in (0.125, 0.875):
                    bound = u + density * (gain + epsilon*log2((1+z)/z))
                    assert bound <= t - 0.005*w
                    checks += 1
    for h in range(1, 6):
        for g in range(1, 6):
            count = sum(sum(v) == 0 for v in product(range(-h, h+1), repeat=g))
            assert count*(2*g*h+1) >= (2*h+1)**g
    print("Numerical overlap checks", checks, "and 25 balanced-vector counts")


def circle_checks():
    # A parameter cell shorter than the interval and the gap. Check the
    # number of traces with <= k new errors against the 2k+1 estimate.
    checks = 0
    for period in range(5, 16):
        for length in range(1, period):
            size = min(length, period-length) // 2
            for sample in combinations(range(period), 4):
                held = {sum((int((x-start) % period < length) << i)
                            for i, x in enumerate(sample))
                        for start in range(size+1)}
                for label in range(16):
                    costs = sorted((p ^ label).bit_count() for p in held)
                    assert all(index <= 2*k for index, k in enumerate(costs))
                    checks += 1
    print("Fixed-length circle checks", checks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    examples()
    pairs()
    triples()
    numerical_checks()
    circle_checks()
