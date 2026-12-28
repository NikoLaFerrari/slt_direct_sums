#!/usr/bin/env python3
"""Second certificate for the PAC blocks, without symmetry reduction.

Rebuild the charges from the probabilities. Sample the degree-five
polynomials on a tensor grid. Recover monomial coefficients by exact
interpolation and verify them on transformed orthants. No project imports.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Enable assertions for the proof checks")

UNIT = 252000
assert UNIT % 720 == 0


def integer(q):
    assert q == int(q)
    return int(q)


def scaled(q):
    return integer(UNIT*q)


def saving(r, a, b):
    """Cost saved against the fair-guess reference, per pair test.

    The coefficient of the overlap c is nonnegative. Substitute the
    indicated lower bound beta*(x+y-L). Return the affine coefficients
    in the order (constant,L,x,y), with x the rate for bit a.
    """
    bias, beta = (([Q(9, 14), Q(1, 7)], [Q(3, 5), 0, Q(2, 5)])
                  if r == 3 else ([Q(3, 5), Q(1, 5)], [Q(3, 10), 0, 0]))
    dx = (2*b-1)*bias[a]
    dy = (2*a-1)*bias[b]
    dc = Q(1, 2)-dx-dy
    assert dc >= 0
    p = dc*beta[a+b]
    return tuple(map(scaled, (2*(a+b == 0), Q(1, 2)-p, dx-Q(1, 2)+p, dy-Q(1, 2)+p)))


def parts(r):
    """At r=4,5 split each pair charge and check the split for all words."""
    q = Q
    charges = {
        (0, 0): (1, -q(1, 200), -q(59, 100)),
        (1, 1): (0, q(1, 4), -q(3, 10)),
        (1, 0): (0, q(9, 20), -q(7, 10)),
        (0, 1): (0, q(1, 20), q(1, 10))}
    for a, b in charges:
        j, k, dx = charges[a, b]
        u, v, dy = charges[b, a]
        assert tuple(map(scaled, (j+u, k+v, dx, dy))) == saving(r, a, b)
    return charges.values()


@lru_cache(maxsize=None)
def gap(t, y):
    p = sum(Q((t-1)**i, factorial(i)) for i in range(2, 6))
    q = sum(Q(y**i, factorial(i)) for i in range(4))
    return scaled(p*q)


@lru_cache(maxsize=None)
def guess(r, y):
    f = ([1, -1, Q(1, 6), 1, -1] if r == 3 else [1, Q(-2, r-1), Q(2, (r-1)**2)])
    return scaled(sum(Q(v, factorial(k))*y**k for k, v in enumerate(f)))


def three(support, word):
    indices = [tuple(i for i in range(3) if bit >> i & 1) for bit in support]
    pairs = [(idx, i, j, saving(3, word[i], word[j]))
             for idx, bits in enumerate(indices) if len(bits) == 2 for i, j in [bits]]
    ones = [(idx, bits[0]) for idx, bits in enumerate(indices) if len(bits) == 1]
    triple = support.index(7) if 7 in support else None

    def value(rates):
        t = [0]*3
        for amt, bits in zip(rates, indices):
            for i in bits:
                t[i] += amt
        total = sum(rates)
        p = sum(gap(x, total-x) for x in t)
        for idx, i in ones:
            p -= rates[idx]*(2*word[i]-1)*guess(3, total-t[i])
        for idx, i, j, (a, b, x, y) in pairs:
            p += rates[idx]*(a+b*total+x*t[i]+y*t[j])
        if triple is not None:
            p += rates[triple]*UNIT
        return p
    return value


def larger(r, key):
    # Polynomial after multiplication of W_i by the individual rate.
    def value(rates):
        t, w = rates
        y = (r-1)*w
        total = t+y
        mu = Q(3*(r-total), 2*(r-1))
        if key == 1:
            payment = scaled(mu)-guess(r, y)
        elif isinstance(key, tuple):
            a, b, d = key
            payment = scaled(mu/2 + a+b*total+d*t)
        else:
            payment = scaled((mu+key-2)/key)
        return gap(t, y)-scaled(mu*total/r)+t*payment
    return value


def inverse_grid():
    # 120 times the monomial coefficient of each Lagrange basis vector.
    polynomials = []
    for i in range(6):
        p = [1]
        d = 1
        for j in range(6):
            if i != j:
                d *= i-j
                p = [a-j*b for a, b in zip([0]+p, p+[0])]
        polynomials.append([integer(Q(120*a, d)) for a in p])
    for i, p in enumerate(polynomials):
        for j in range(6):
            assert sum(a*j**k for k, a in enumerate(p)) == 120*(i == j)
    return tuple(zip(*polynomials))


INVERSE = inverse_grid()
# The two rational changes of coordinates are t=s/(2+s) and t=1+2s.
# Multiply the first child by (2+s)^5. Both new variables span [0,infinity).
LEFT = [[2**(5-i)*comb(5-j, i-j) if i >= j else 0 for j in range(6)] for i in range(6)]
RIGHT = [[2**i*comb(j, i) if i <= j else 0 for j in range(6)] for i in range(6)]


def transform(data, matrix, axis, dim):
    # Vary just this coordinate. The others fix the same tensor slice.
    step = 6**(dim-axis-1)
    out = [0]*len(data)
    for start in range(0, len(data), 6*step):
        for base in range(start, start+step):
            a, b, c, d, e, f = data[base:base+6*step:step]
            if not (a or b or c or d or e or f):
                continue
            out[base:base+6*step:step] = [
                aa*a+bb*b+cc*c+dd*d+ee*e+ff*f for aa, bb, cc, dd, ee, ff in matrix]
    return out


def close(bounds, support, singleton):
    if any(d == 0 for _, _, _, d in bounds):
        return False
    if singleton:
        # Here the second variable is y/(r-1). The local proof in the
        # audit needs only |t-1|, |y/(r-1)-1| <= 1/100.
        return all(100*a >= 99*c and 100*b <= 101*d for a, b, c, d in bounds)
    if not support:
        return False
    # A smaller local box than in the primary proof.
    tlo, thi = [0]*3, [0]*3
    extra = 0
    for bit, (a, b, c, d) in zip(support, bounds):
        for i in range(3):
            if bit >> i & 1:
                tlo[i] += Q(a, c)
                thi[i] += Q(b, d)
        extra += (bit.bit_count()-1)*Q(b, d)
    return min(tlo) >= Q(97, 100) and max(thi) <= Q(103, 100) and extra <= Q(3, 100)


def prove(value, support=(), singleton=False):
    dim = 4 if support else 2
    data = [value(rates) for rates in product(range(6), repeat=dim)]
    for axis in range(dim):
        data = transform(data, INVERSE, axis, dim)
    visited = positive = local = 0
    # Each box coordinate represents (a+b*t)/(c+d*t), initially t.
    todo = [(data, [(0, 1, 1, 0)]*dim, 0)]
    while todo:
        data, bounds, depth = todo.pop()
        visited += 1
        if min(data) >= 0:
            positive += 1
            continue
        if close(bounds, support, singleton):
            local += 1
            continue
        assert depth < 96, (support, bounds)
        axis = (dim-1) - depth % dim
        a, b, c, d = bounds[axis]
        for matrix, edge in ((LEFT, (2*a, a+b, 2*c, c+d)),
                             (RIGHT, (a+b, 2*b, c+d, 2*d))):
            child = bounds.copy()
            child[axis] = edge
            todo.append((transform(data, matrix, axis, dim), child, depth+1))
    assert 2*(positive+local) == visited+1
    return positive, local


def inspect(r):
    if r == 3:
        tasks = [prove(three(s, w), support=s)
                 for s in combinations(range(1, 8), 4) for w in product(range(2), repeat=3)]
    else:
        tasks = [prove(larger(r, k), singleton=(k == 1))
                 for k in [1, *parts(r), *range(3, r+1)]]
    print(r, "bits,", len(tasks), "polynomials, terminal boxes by sign and local proof",
          tuple(map(sum, zip(*tasks))), flush=True)


if __name__ == "__main__":
    for r in (4, 5, 3):
        inspect(r)
