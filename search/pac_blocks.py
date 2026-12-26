#!/usr/bin/env python3
"""Exact polynomial certificates for binary realizable products of sizes 3, 4, 5.

Run with python3 -B search/pac_blocks.py. This program uses the standard
library only. Bernstein coefficients are stored with positive common factors.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

ZERO = (0, 0, 0, 0)


class Poly(dict):
    """Polynomial with rational coefficients and at most four variables."""

    @staticmethod
    def make(x):
        return x if isinstance(x, Poly) else Poly({ZERO: x})

    def __add__(self, value):
        out = Poly(self)
        for k, b in self.make(value).items():
            out[k] = out.get(k, 0) + b
        return out

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, value):
        out = Poly()
        for i, x in self.items():
            for j, y in self.make(value).items():
                if x and y:
                    k = tuple(a+b for a, b in zip(i, j))
                    out[k] = out.get(k, 0) + x*y
        return out

    __rmul__ = __mul__

    def __pow__(self, n):
        if not n:
            return self.make(1)
        return self**(n-1) * self


def variable(i):
    return Poly({tuple(int(i == j) for j in range(4)): 1})


def gap(t, y):
    # Taylor lower bound on exp(y) * (exp(t-1)-t).
    z = t-1
    return ((20*(t+2)*z**2 + (t+4)*z**4)
            * (6+6*y+3*y**2+y**3) * Q(1, 720))


def three_rates(support, ones):
    # Bits 0 through ones-1 have true value one. A nonempty mask S
    # represents a possible subset observed on a row.
    weights = {S: variable(i) for i, S in enumerate(support)}
    L = sum(weights.values())
    rate = [sum((w for S, w in weights.items() if S >> i & 1), Poly())
            for i in range(3)]
    result = Poly()
    for i, t in enumerate(rate):
        y = L-t
        result += gap(t, y)
        sign = 1 if i < ones else -1
        g = (2-y)**2 * (6-y*y) * Q(1, 24)
        result -= sign * weights.get(1 << i, 0) * g
    for S, weight in weights.items():
        I = [i for i in range(3) if S >> i & 1]
        if len(I) == 3:
            result += weight
        if len(I) != 2:
            continue
        i, j = I
        x, y = rate[i], rate[j]
        if j < ones:
            saving = (29*L-19*(x+y))*Q(1, 70)
        elif i >= ones:
            saving = (28-8*L-x-y)*Q(1, 14)
        else:
            saving = (7*L+2*y-9*x)*Q(1, 14)
        result += weight * saving
    return result


def four_five_rates(r):
    t, y = variable(0), variable(1)
    L = t+y
    mu = (r-L)*Q(3, 2*(r-1))
    base = gap(t, y) - mu*L*Q(1, r)
    for charge in (1-L*Q(1, 200)-t*Q(59, 100),
                   L*Q(1, 4)-t*Q(3, 10),
                   L*Q(9, 20)-t*Q(7, 10),
                   L*Q(1, 20)+t*Q(1, 10)):
        yield base + t*(mu*Q(1, 2)+charge)
    for k in range(3, r+1):
        yield base + t*(mu+k-2)*Q(1, k)


def canonical(support, ones):
    for pi in permutations(range(3)):
        if any((pi[i] < ones) != (i < ones) for i in range(3)):
            continue
        new = tuple(sorted(sum(1 << pi[i] for i in range(3) if S >> i & 1)
                           for S in support))
        if new < support:
            return False
    return True


def bernstein(p, dim):
    # Substitute x = v/(1-v) per coordinate, multiply by (1-v)^5.
    # This turns monomials directly into unnormalized Bernstein terms.
    out = [0]*(6**dim)
    for powers, value in p.items():
        if not value:
            continue
        assert not any(powers[dim:]) and 0 <= min(powers) <= max(powers) <= 5
        den = prod(comb(5, i) for i in powers[:dim])
        b = Q(value)*(10**dim)*720*7*5*4 / den
        assert b.denominator == 1
        index = sum(powers[i]*6**i for i in range(dim))
        out[index] = int(b)
    return out


def bisect(p, axis):
    # Each child uses 32 times the midpoint de Casteljau coefficients.
    step = 6**axis
    left, right = [0]*len(p), [0]*len(p)
    for start in range(0, len(p), 6*step):
        for i in range(start, start+step):
            a, b, c, d, e, f = p[i:i+6*step:step]
            last = a+5*b+10*c+10*d+5*e+f
            left[i:i+6*step:step] = (
                32*a, 16*(a+b), 8*(a+2*b+c), 4*(a+3*b+3*c+d),
                2*(a+4*b+6*c+4*d+e), last)
            right[i:i+6*step:step] = (
                last, 2*(b+4*c+6*d+4*e+f), 4*(c+3*d+3*e+f),
                8*(d+2*e+f), 16*(e+f), 32*f)
    return left, right


def close_to_equality(bounds, support):
    if not {1, 2, 4}.issubset(support):
        return False
    b = 0
    lo = [Q(0)]*3
    hi = lo[:]
    for S, (l, r) in zip(support, bounds):
        if r == 1:
            return False
        for i in range(3):
            if S >> i & 1:
                lo[i] += l/(1-l)
                hi[i] += r/(1-r)
        b += (S.bit_count()-1)*r/(1-r)
    return min(lo) >= Q(24, 25) and max(hi) <= Q(26, 25) and b <= Q(1, 25)


def certify(poly, support=()):
    dim = 4 if support else 2
    initial = bernstein(poly, dim)
    work = [(initial, 0, [(Q(0), Q(1))]*dim)]
    count = Counter(polynomials=1)
    while work:
        block, depth, bounds = work.pop()
        if min(block) >= 0:
            count["positive"] += 1
            continue
        if support and depth >= 12 and close_to_equality(bounds, support):
            count["local"] += 1
            continue
        if depth >= 70:
            raise AssertionError((support, depth, bounds, min(block)))
        i = depth % dim
        l, r = bounds[i]
        mid = (l+r)/2
        for p, curr in zip(bisect(block, i), [(l, mid), (mid, r)]):
            work.append((p, depth+1, bounds[:i]+[curr]+bounds[i+1:]))
        count["splits"] += 1
    assert count["splits"]+1 == count["positive"]+count["local"]
    return count


def main():
    for r in (4, 5):
        total = Counter()
        for p in four_five_rates(r):
            total.update(certify(p))
        print("Tasks", r, dict(total), flush=True)
    total = Counter()
    for ones in range(4):
        for support in combinations(range(1, 8), 4):
            if canonical(support, ones):
                total.update(certify(three_rates(support, ones), support))
    assert total["polynomials"] == 62
    print("Tasks 3", dict(total))
    print("All polynomial certificates passed.")


if __name__ == "__main__":
    main()

