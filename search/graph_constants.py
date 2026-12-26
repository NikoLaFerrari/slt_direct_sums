"""Finite verifications for Graph dimension of products, the leading constant.

Run with Python 3.10+ and the standard library. All checks use integers
or rational numbers. The search for examples is separate from the proof.
"""
from fractions import Fraction
from itertools import combinations
from math import comb

# A subset is the integer with a one in each of its positions, starting at 0.
LEFT = (0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 24, 26, 27, 32, 36, 37, 48, 64, 68,
        80, 84, 88, 112, 120, 128, 130, 160, 162, 164, 192, 194, 195, 208, 216)
RIGHT = (0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 16, 17, 18, 25, 32, 33, 35, 36,
         40, 64, 65, 73, 80, 82, 96, 100, 128, 132, 133, 136, 138, 144, 148, 164, 180, 228)

# Position x in each string is the cost of the subset with mask x.
FILTERS = {
    7: (
        "0777777777127712777777737773221177777773777777737777773373332233"
        "7772777277727332777372727772723177777777737333727333333273322231"
    ),
    8: (
        "0888888888888888888888838888888388888883888883838883883388838333"
        "8181828288888888888188818888888412888288888882848888888488848444"
        "8888888388888333888388838883333388838383228822838333833333332222"
        "8888828288883232888888828884843212888284128432428884844484444242"
    ),
    9: (
        "0999999999999999999999999999999999999999999999999999999999999994"
        "9999999912999999999999991199999499939393999999949999999499949944"
        "9999999999999999999999999999999492929932999999349999999499949434"
        "9293993392339933999399933133943392929932999994349994944494444434"
        "9999999999999999999999999399999499939333939993939999999393999343"
        "1293199993999994999999999394999422221313999494449994944494444444"
        "9299999992999994999999949293944393939333939393339994933393434333"
        "9232993392939933999494439243443392229422924244329444944292424432"
    ),
}

# Endpoints are in thousandths. Each triple lists (length, cost weight,
# uncovered weight). None denotes the rule using runs of length at least 2.
COVER = (
    (0, 570, (8, 4, 5), None),
    (570, 628, (8, 5, 4), (8, 4, 5)),
    (628, 673, (9, 7, 5), (8, 5, 4)),
    (673, 1000, (7, 7, 4), (7, 7, 5)),
)


def masks(n, k):
    for positions in combinations(range(n), k):
        yield sum(1 << i for i in positions)


def subsets(t):
    x = t
    while x:
        yield x
        x = (x - 1) & t
    yield 0


def check_eight():
    for fam in (LEFT, RIGHT):
        assert min(fam) == 0 and max(fam) < 256 and len(fam) == len(set(fam))
        for k, wanted in [(2, True), (3, False)]:
            full = [len({x & t for x in fam}) == 1 << k for t in masks(8, k)]
            assert any(full) == wanted
    assert {x | y for x in LEFT for y in RIGHT} == set(range(256))
    print("Both dimensions 2, family sizes", len(LEFT), len(RIGHT), "and 256 unions")


def growth(n, d):
    return sum(comb(n, i) for i in range(d+1))


def upper():
    m = 12
    g = [Fraction(1, growth(m-i, 2)) for i in range(m+1)]
    value = sum(comb(m, k) * min(g[i] + g[k-i] for i in range(k+1))
                for k in range(m+1))
    bound = 2*growth(m, 2)
    assert value > bound
    print("Two-factor charge at 12:", value, ">", bound)
    # h(206/394) > h(47/394)+(291/394)*h(47/291).
    left = 47**94 * 347**347 * 244**244
    right = 206**206 * 188**188 * 291**291
    assert left > right
    print("Strict entropy inequality at 394/47 verified")


def check_filters():
    for n, digits in FILTERS.items():
        assert len(digits) == 1 << n and digits[0] == '0'
        assert set(digits) <= set(str(i) for i in range(n+1))
        cost = list(map(int, digits))
        count = 0
        for s in range(1, 1 << n):
            j = s.bit_count()
            seen = {y & s for y, v in enumerate(cost) if v < j}
            assert len(seen) < 1 << j
            count += 1
        print("Length", n, "verified", count, "missing-pattern conditions")


def slack(rule):
    """Coefficients of positive multiples of 5/28 minus the two means.

    Degree r uses the unnormalized basis p^i(1-p)^(r-i), including zeros.
    """
    if rule is None:
        # 2p^2(1-p) and p(1-p)^2.
        n = 3
        c, u, multiplier = [0, 0, 2, 0], [0, 1, 0, 0], 1
    else:
        n, i, j = rule
        cost = list(map(int, FILTERS[n]))
        c, u, multiplier = [0]*(n+1), [0]*(n+1), n
        for x in range(1 << n):
            _, picked, rest = min(
                (i*cost[y] + j*(x ^ y).bit_count(), cost[y], (x ^ y).bit_count())
                for y in subsets(x))
            c[x.bit_count()] += picked
            u[x.bit_count()] += rest
    return tuple([5*multiplier*comb(n, k)-28*v for k, v in enumerate(row)]
                 for row in (c, u))


def mul(x, y):
    ret = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            ret[i+j] += a*b
    return ret


def transformed(f, lo, hi, scale):
    """Clear denominators after p=(lo+hi*x)/(scale*(1+x))."""
    n = len(f)-1
    g = [0]*(n+1)
    for k, v in enumerate(f):
        h = [v]
        for _ in range(k):
            h = mul(h, (lo, hi))
        for _ in range(n-k):
            h = mul(h, (scale-lo, scale-hi))
        g = [a+b for a, b in zip(g, h)]
    return g


def certify(f, lo, hi, strict, scale=1000, depth=0):
    """Prove nonnegativity (or positivity) via dyadic subdivision."""
    a = transformed(f, lo, hi, scale)
    if min(a) >= 0 and (not strict or min(a[0], a[-1]) > 0):
        return 1, depth
    assert depth < 16
    u, d = certify(f, 2*lo, lo+hi, strict, 2*scale, depth+1)
    v, e = certify(f, lo+hi, 2*hi, strict, 2*scale, depth+1)
    return u+v, max(d, e)


def lower():
    last = 0
    for lo, hi, x, y in COVER:
        assert lo == last and lo < hi
        a, b = slack(x)
        c, d = slack(y)
        det = [u-v for u, v in zip(mul(a, d), mul(b, c))]
        proof = [certify(f, lo, hi, strict) for f, strict in
                 ((a, True), (d, True), (det, False))]
        print((lo, hi), "leaf counts and depths", proof)
        last = hi
    assert last == 1000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    check_eight()
    upper()
    check_filters()
    lower()
    print("All checks passed.")
