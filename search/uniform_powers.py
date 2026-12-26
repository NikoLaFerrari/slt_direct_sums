"""Check the restricted-support identity and the two extremal class designs."""
from itertools import product, combinations


def subsets(t):
    x = t
    while x:
        yield x
        x = (x-1) & t
    yield 0


def support_test():
    # A possible marginal error family on four positions must contain zero.
    n = 4
    comparisons = 0
    for a in range(1 << ((1 << n)-1)):
        words = [0] + [x for x in range(1, 1 << n) if a >> (x-1) & 1]
        free = [0]*(n+1)
        singles = [0]*(n+1)
        for mask in range(1 << n):
            union = isolated = 0
            for x in words:
                observed = x & mask
                if not observed:
                    union |= x
                elif observed.bit_count() == 1:
                    isolated |= observed
            size = mask.bit_count()
            free[size] += union.bit_count()
            singles[size] += isolated.bit_count()
        assert free[:-1] == singles[1:]
        comparisons += n
    print(1 << 15, "error families,", comparisons, "support comparisons")


def invariants(words, n):
    d = s = 0
    for mask in range(1 << n):
        projected = {x & mask for x in words}
        size = mask.bit_count()
        if len(projected) == 1 << size:
            d = max(d, size)
        if size <= s or len(projected) <= size:
            continue
        singles = [1 << i for i in range(n) if mask >> i & 1]
        if any(all(v ^ bit in projected for bit in singles) for v in projected):
            s = size
    return d, s


def branch(k):
    if k == 1:
        return {0, 1}, 1
    return ({0} | {((1 << depth)-1) << (3*j)
                   for j in range(k) for depth in range(1, 4)}, 3*k)


def examples():
    total = 0
    for d in range(1, 6):
        for s in range(d, 11):
            small = set(range(1 << d)) | {1 << i for i in range(d, s)}
            assert invariants(small, s) == (d, s)
            total += 1
        for s in range(d, 6):
            q, t = divmod(s, d)
            full, n = {0}, 0
            for i in range(d):
                block, m = branch(q + (i < t))
                full = {x | (y << n) for x in full for y in block}
                n += m
            assert invariants(full, n) == (d, s)
            total += 1
    print(total, "finite variants with exact graph dimension and star number")


def one_point():
    # All classes on three binary inputs. Test the deficit against every
    # empirical law of denominator six on the six labeled observations.
    n = 3
    observations = list(product(range(n), (0, 1)))
    laws = []
    for bars in combinations(range(11), 5):
        row = (-1,) + bars + (11,)
        weights = [b-a-1 for a, b in zip(row, row[1:])]
        assert sum(weights) == 6
        laws.append(weights)
    tests = 0
    for m in range(1, 1 << (1 << n)):
        h = [j for j in range(1 << n) if m >> j & 1]
        _, s = invariants(h, n)
        rows = [tuple(int((f >> x & 1) != y) for x, y in observations)
                for f in h]
        for weights in laws:
            minimum = [6]*6
            for bits in rows:
                loss = sum(a*b for a, b in zip(weights, bits))
                for i, err in enumerate(bits):
                    minimum[i] = min(minimum[i], loss if err else 6-loss)
            numerator = sum(a*b for a, b in zip(weights, minimum))
            assert 4*(s+1)*numerator >= 36
            tests += 1
    print(tests, "binary class and empirical law comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the verification")
    support_test()
    examples()
    one_point()
    print("All checks passed.")

