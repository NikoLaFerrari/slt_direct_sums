#!/usr/bin/env python3
"""Sharp three-draw threshold, the local calculation in Uniform Ambiguity.

No floating-point arithmetic. The independent program three_draw_bounds.py
--precision handles the global reduction. This file derives the local score
polynomial, tests the Hessian bounds and encloses its maximal value.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

# Twice the row probabilities in the coordinates (b,c,u,v,w).
ROWS = ("100", "010", "001", "110", "101", "000")
BITS = tuple(tuple(map(int, row)) for row in ROWS)


def require(ok, *info):
    if not ok:
        raise ArithmeticError(info)


class Poly(dict):
    """Integer or rational coefficients. Keys list indices with repetitions."""
    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly({(): other})
        z = self.copy()
        for ix, x in other.items():
            z[ix] = z.get(ix, 0) + x
        return Poly({ix: n for ix, n in z.items() if n})

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return (-1)*self + other

    def __mul__(self, other):
        if not isinstance(other, Poly):
            other = Poly({(): other})
        z = defaultdict(int)
        for ix, x in self.items():
            for iy, y in other.items():
                z[tuple(sorted(ix+iy))] += x*y
        return Poly({ix: n for ix, n in z.items() if n})

    __rmul__ = __mul__

    def sub(self, p):
        return sum(x*prod(p[e] for e in ix) for ix, x in self.items())

    def diff(self, i):
        z = Poly()
        for ix, x in self.items():
            if i in ix:
                rem = list(ix)
                rem.remove(i)
                z[tuple(rem)] = ix.count(i)*x
        return z


b, c, u, v, w = [Poly({(i,): 1}) for i in range(5)]
a = 1-b-c
mass = (a+u, b-v, c-w, b+v, c+w, a-u)


def local_form():
    # Coordinates are symmetric under b,c interchange and v,w interchange.
    # Work in b <= c. Verify each affine choice at the 24 vertices.
    corners = [(y, z, *d) for y, z in ((4, 4), (4, 5), (5, 5))
               for d in product((-3, 3), repeat=3)]
    vertices = [(Q(y, 12), Q(z, 12), *(Q(r, 96) for r in d)) for y, z, *d in corners]
    for p in vertices:
        weights = [x.sub(p) for x in mass]
        require(min(weights) >= 0 and sum(weights) == 2)
    mid = (Q(36, 100), Q(39, 100), 0, 0, 0)
    means = [sum(x*row[j] for x, row in zip(mass, BITS)) for j in range(3)]
    winners = {}
    total = Poly()
    for ix in product(range(6), repeat=3):
        counts = tuple(sum(BITS[i][j] for i in ix) for j in range(3))
        if counts not in winners:
            scores = [sign*(2*n-3*m) for n, m in zip(counts, means) for sign in (-1, 1)]
            win = max(scores, key=lambda x: x.sub(mid))
            for p in vertices:
                require(win.sub(p) == max(x.sub(p) for x in scores), counts, p)
            winners[counts] = win
        total += prod(mass[i] for i in ix)*winners[counts]
    # Triple weights have divisor 8, the signed deviations divisor 6.
    require(len(winners) == 40)
    require(all(sum(i >= 2 for i in ix) in (0, 2, 4) and len(ix) <= 4 for ix in total))
    print("216 ordered triples, 40 distinct counts, 24 vertices per count")
    return total


def det(m):
    r = Poly()
    for ix in permutations(range(len(m))):
        inv = sum(x > y for i, x in enumerate(ix) for y in ix[i+1:])
        r += (-1)**inv * prod(row[k] for row, k in zip(m, ix))
    return r


def curvature(f):
    # For -H-I in each of the two blocks at zero imbalance, expand every
    # leading principal minor at b=c=3/8. Bound the centered monomials on
    # the whole square, not only its half with b<=c.
    args = (b+Q(3, 8), c+Q(3, 8), 0, 0, 0)
    floors = []
    for ix in [(0,), (0, 1), (2,), (2, 3), (2, 3, 4)]:
        m = [[(-1)*f.diff(i).diff(j)-int(i == j) for j in ix] for i in ix]
        shifted = det(m).sub(args)
        bound = shifted[()] - sum(abs(v)*Q(1, 24)**len(k) for k, v in shifted.items() if k)
        floors.append(bound)
    require(floors == [Q(385, 4), Q(703823, 64), Q(61, 2), Q(8073, 32), Q(578239, 512)])
    cap = sum(abs(v) for ix, v in f.items() if len(ix) == 4 and min(ix) >= 2)
    require(cap == 342 and 2*cap < 32**2)
    print("Minor lower bounds", *(str(q) for q in floors))
    print("Imbalance quartic coefficient sum", cap)


def direct_score(weights):
    # Evaluate from the definitions independently of the polynomial.
    den = sum(weights)
    m = [3*sum(t*row[j] for t, row in zip(weights, BITS)) for j in range(3)]
    s = 0
    for i, j, k in product(range(6), repeat=3):
        value = max(abs(den*(x+y+z)-a) for x, y, z, a in zip(BITS[i], BITS[j], BITS[k], m))
        s += weights[i]*weights[j]*weights[k]*value
    return Q(s, 3*den**4)


def enclose(f):
    g = f.sub((b, c, 0, 0, 0))
    expected = (6+36*c+144*b*c-108*c*c
                +42*b*b*b-180*b*b*c-72*b*c*c+150*c*c*c
                -48*b*b*b*b-36*b*b*b*c+108*b*b*c*c-108*b*c*c*c-84*c*c*c*c)
    require(g == expected)
    d, y, z = 10**18, 378377117034794351, 384193971491464109
    p = (Q(y, d), Q(z, d))
    r = Q(1, 10**15)
    require(Q(1, 3) < p[0]-r < p[0]+r < p[1]-r < p[1]+r < Q(5, 12))
    h = sum(g.diff(i).sub(p)**2 for i in range(2))
    require(h < Q(1, 10**32) and 4*h < r*r)
    lower = g.sub(p)/48
    upper = lower+h/96
    require(direct_score([d-y-z, y, z, y, z, d-y-z]) == lower)
    require(Q(1507, 4000) < lower and upper < Q(9419, 25000))
    require(Q(3, 8)-Q(9331, 25000) > upper-Q(3, 8))
    # Other possible close pairs come from the gaps in the table.
    for left, right in [(Q(8, 25), Q(33, 100)), (Q(1, 3), Q(43, 128)),
                        (Q(7, 20), Q(9, 25)), (Q(3, 8), Q(9419, 25000))]:
        require(right-left > upper-Q(3, 8))
    scale = 10**30
    for name, base, factor, target in [
            ("B", 0, 1, 376751927632882191736680565772),
            ("gap", Q(3, 8), 1, 1751927632882191736680565772),
            ("threshold", Q(3, 8), 2, 875963816441095868340282886)]:
        require(target < scale*(lower-base)/factor <= scale*(upper-base)/factor < target+1)
        print(f"{name} in ({target}, {target+1}) / 10^30")


if __name__ == "__main__":
    f = local_form()
    curvature(f)
    enclose(f)
