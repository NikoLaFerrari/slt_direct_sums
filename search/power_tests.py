"""Independent finite tests for ds_powers.pdf. Python standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def harmonic(n):
    return sum((Fraction(1, i) for i in range(1, n+1)), Fraction())


def identities():
    # A position is assigned to t factors out of r. Count its weight in
    # each subset size using exact integer binomial coefficients.
    tests = 0
    for r in range(1, 81):
        for t in range(1, r+1):
            value = Fraction()
            for w in range(2, r+1):
                hit = comb(r, w)-comb(r-t, w)-t*comb(r-t, w-1)
                value += Fraction(r*hit, w*(w-1)*comb(r, w))
            assert value == t-1
            tests += 1
        exact = 3*r-1+sum(Fraction(r*(w-1), w*(w-1)) for w in range(2, r+1))
        assert exact == r*(2+harmonic(r-1))
    print(f"{tests:,} hypergeometric identities, all r through 80")


def bitrow(k, m):
    """The k-th vertex in the cycle of binary prefixes and suffixes."""
    return tuple(int(i < k % m) ^ (k // m) for i in range(m))


def project(table, subset):
    return {tuple(row[i] for i in subset) for row in table}


def peel(table):
    current = set(table)
    n = len(next(iter(current)))
    while current:
        old = len(current)
        for i in range(n):
            counts = Counter(row[:i]+row[i+1:] for row in current)
            current = {row for row in current if counts[row[:i]+row[i+1:]] > 1}
        if len(current) == old:
            break
    return current


def tokens(k, r):
    # k independently named binary rows in a single factor, r factors.
    # Only diagonal product inputs are needed in the witness.
    n = k*r
    m = n+1
    binary = [bitrow(i, m) for i in range(2*m)]
    assert len(set(binary)) == 2*m
    for row, nxt in zip(binary, binary[1:]+binary[:1]):
        assert sum(a != b for a, b in zip(row, nxt)) == 1

    def trace(vertices):
        # Flatten the k-bit labels of each of the r factors.
        return tuple(zip(*(binary[x] for x in vertices)))

    count = 0
    for places in permutations(range(m), n):
        for signs in product((0, m), repeat=n):
            vertices = tuple(a+b for a, b in zip(places, signs))
            row = trace(vertices)
            for i in range(m):
                # Edge i goes from i to i+1, in cyclic order.
                target = tuple((x + int(x % m == i) - int(x % m == (i+1) % m)) % (2*m)
                               for x in vertices)
                assert len(set(x % m for x in target)) == n
                other = trace(target)
                assert other[i] != row[i]
                assert other[:i]+other[i+1:] == row[:i]+row[i+1:]
                count += 1
    assert count == m * factorial(m) * 2**n
    print(f"k={k}, r={r}, {m} positions, {count//m:,} rows, {count:,} moves")


def check_slices(k, m):
    # The marginal on the m queried positions has DS exactly k+1.
    # Every nonempty slice at a single input has DS exactly k.
    binary = [bitrow(i, m) for i in range(2*m)]
    table = {tuple(zip(*rows)) for rows in product(binary, repeat=k)}
    assert peel(project(table, range(k+1)))
    for subset in combinations(range(m), k+2):
        assert not peel(project(table, subset))
    checks = 0
    for x in range(m):
        for label in product((0, 1), repeat=k):
            sub = {row for row in table if row[x] == label}
            left = [i for i in range(m) if i != x]
            assert any(peel(project(sub, b)) for b in combinations(left, k))
            for b in combinations(left, k+1):
                assert not peel(project(sub, b))
                checks += 1
    print(f"k={k}, m={m}, DS={k+1}, all {m*2**k} slices of DS={k},"
          f" {checks:,} forbidden slice projections empty")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    identities()
    for k in (1, 2, 3):
        check_slices(k, 6)
    for k, r in [(1, 1), (1, 2), (1, 3), (2, 2), (1, 5)]:
        tokens(k, r)
