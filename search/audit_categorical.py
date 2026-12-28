#!/usr/bin/env python3
"""Three-draw categorical stability in Uniform Ambiguity, pp. 35–40.

Four variables suffice. The low-mass calculation uses a telescoping tail
estimate. For a heavy atom we use the first three masses and one trial mass.
All certificate decisions use integers or fractions of integers.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, lcm


def require(test, message="failed exact inequality"):
    if not test:
        raise ArithmeticError(message)


# A row encodes an affine expression <= 0, constant term first.
ORDER = [(0, -1, 1, 0, 0), (0, 0, -1, 1, 0),
         (0, 0, 0, -1, 1), (0, 0, 0, 0, -1)]
SMALL = (-1, 3, 0, 0, 0)
CUTS = [(-1, 3, 0, 0, 3), (-1, 0, 3, 0, 3), (-1, 0, 0, 3, 3),
        (-2, 0, 3, 3, 3), (-1, 1, 1, 1, 1)]


def negate(a):
    return tuple(-x for x in a)


def affine(a, v):
    return a[0] + sum(x*y for x, y in zip(a[1:], v))


def vertex(eq):
    """Solve four affine equalities, skipping dependent choices."""
    a = [[Q(x) for x in row[1:] + row[:1]] for row in eq]
    for j in range(4):
        i = next((i for i in range(j, 4) if a[i][j]), None)
        if i is None:
            return None
        a[j], a[i] = a[i], a[j]
        b = a[j] = [x/a[j][j] for x in a[j]]
        for k, row in enumerate(a):
            if k != j:
                a[k] = [x-row[j]*y for x, y in zip(row, b)]
    return tuple(-row[-1] for row in a)


def vertices(rows):
    v = set()
    for eq in combinations(rows, 4):
        p = vertex(eq)
        if p and all(affine(a, p) <= 0 for a in rows):
            v.add(p)
    return tuple(sorted(v))


def cells(v, rows, k=4):
    """Cone from the least vertex to every facet missing it."""
    if len(v) < k+1:
        return
    if len(v) == k+1:
        yield v
        return
    for a in rows:
        if affine(a, v[0]) < 0:
            w = tuple(p for p in v if not affine(a, p))
            for s in cells(w, rows, k-1):
                yield (v[0],) + s


class Poly(dict):
    """Homogeneous polynomial. The key (0, 0, 2) means u_0^2 u_2."""
    def __add__(self, q):
        r = self.copy()
        for ix, y in q.items():
            r[ix] = r.get(ix, 0) + y
        return Poly(r)

    def __sub__(self, q):
        return self + (-1)*q

    def __rmul__(self, y):
        return Poly({ix: z*y for ix, z in self.items()})

    def __mul__(self, q):
        r = defaultdict(int)
        for ix, x in self.items():
            for iy, y in q.items():
                r[tuple(sorted(ix+iy))] += x*y
        return Poly(r)

    def __pow__(self, n):
        if n == 0:
            return Poly({(): 1})
        if n == 1:
            return self
        if n % 2:
            return self**(n-1)*self
        a = self**(n//2)
        return a*a


def forms(v):
    den = lcm(*(x.denominator for p in v for x in p))

    def form(c):
        return Poly({(i,): int(den*f) for i, f in enumerate(c) if f})

    return form([1]*len(v)), *(form(x) for x in zip(*v))


def low(v, region):
    """Regions A through E. Form J = 3 H and homogenize 1 - 24 H."""
    d, x, y, z, w = forms(v)

    def R(u):
        return u**2*(3*d**2-10*u*d+6*u**2)

    a, b, c, f = [d-3*i for i in (x, y, z, w)]
    j = R(x)+R(y)+R(z)+R(w) - 6*(
        x*y*z*(f if region >= 3 else 3*z) +
        x*y*w*(c if region >= 3 else 3*w) +
        x*z*w*(b if region >= 2 else 3*w) +
        y*z*w*(a if region >= 1 else 3*w))
    g = d**4-8*j
    if region == 4:
        # (spread + t^3)/8 <= 1/24 - H <= (spread + t^3)/4
        m = d**2*((x-y)**2+(x-z)**2+(x-w)**2+(y-z)**2+(y-w)**2+(z-w)**2)
        m += d*(d-x-y-z-w)**3
        return [g-3*m, 6*m-g]

    g = 1250*g-d**4  # 30000 (1/24 - H - 1/30000)
    if region == 0:
        D = d**2-6*(x*y+(x+y)*(z+w)+z*w)
        return [g, 58*d**2*g-30000*D**3]
    if region == 1:
        D = d**2-6*x*(y+z+w)-2*(2*y+z)*a
        return [g, 36*d**2*g-30000*D**3]
    D = d**2-2*(x*(c if region == 3 else 3*y)+2*x*b+(2*y+z)*a)
    return [35*d*g-90000*(d-x-y-z-w)*D**2]


def high(v):
    """Use the affine interpolant of each convex score on this simplex."""
    d, x, y, z, u = forms(v)
    head = (x, y, z)
    t = d-x-y-z

    def upper(*args):
        return Poly({(k,): max(p.get((k,), 0) for p in args) for k in range(len(v))})

    def norm(idx):
        p = [idx.count(j)*d-3*head[j] for j in range(3)]
        return upper(*p, *((-1)*q for q in p))

    f = 0*d**4
    for r in combinations_with_replacement(range(3), 3):
        i, j, k = r
        copies = 1 if i == k else 3 if i == j or j == k else 6
        f += copies*head[i]*head[j]*head[k]*upper(norm(r), 3*z)
    for i, j in combinations_with_replacement(range(3), 2):
        f += (3 if i == j else 6)*head[i]*head[j]*t*upper(norm((i, j)), d-3*u)
    for i in range(3):
        b = y if i == 0 else x
        f += 3*t*head[i]*((t-u)*upper(d, 3*head[i]-d, 3*b)+u*upper(2*d-3*u, 3*b))
    f += 3*t*(t-u)*(t+u)*x + 3*t*u*(t-u)*upper(0*d, 2*d-3*u-3*x) + 3*t*u**2*(d-u)
    return [11249*d**4-10000*f]  # 3 times the deviation is <= 11249/10000


def weight(t):
    m = 1
    for i in set(t):
        m *= factorial(t.count(i))
    return m


def distance(v, i, j):
    return sum((a-b)**2 for a, b in zip(v[i], v[j]))


def check(v, obj, depth=0):
    """Accept only when every integer coefficient is nonnegative."""
    require(depth < 40, "subdivision limit")
    polys = obj(v)
    bad = next((a for a in polys if min(a.values()) < 0), None)
    if bad is None:
        return 1, depth
    ix = min(bad, key=lambda i: (bad[i]*weight(i), i))
    require(len(set(ix)) > 1, "negative value at a vertex")
    i, j = max(combinations(sorted(set(ix)), 2), key=lambda ab: distance(v, *ab))
    m = tuple((a+b)/2 for a, b in zip(v[i], v[j]))
    left, right = [check(v[:l]+(m,)+v[l+1:], obj, depth+1) for l in (i, j)]
    return left[0]+right[0], max(left[1], right[1])


def region_check(name, rows, obj):
    v = vertices(rows)
    parts = list(cells(v, rows))
    require(parts)
    totals = [check(s, obj) for s in parts]
    leaves = sum(a for a, _ in totals)
    depth = max(b for _, b in totals)
    print(f"{name}  vertices {len(v)}, initial {len(parts)}, leaves {leaves}, depth {depth}")
    return leaves

def tail_constants():
    # The discriminant test and the change of variables s = r u/(1+u).
    r = Q(13, 30)
    A = 216*r**3+Q(1073, 6)
    B = 108*r*r+58
    require(72*r*A-B*B == Q(133, 625))
    require(B*(4-9*r*r) > 2*r*A)
    f = [56, Q(1073, 6), -1206, 0, 2646]
    coeff = [sum(f[i]*r**i*comb(4-i, k-i) for i in range(k+1)) for k in range(5)]
    require(min(coeff) > 0)
    require(49**2 < 4*9*67 and 48**2 < 4*6*116)
    require(Q(20, 13)*(Q(20, 13)+Q(40, 19)) < Q(45, 8))
    print("Tail quartic coefficients", *(str(x) for x in coeff))


def partitions(n, top):
    if n == 0:
        yield ()
    for i in range(min(n, top), 0, -1):
        for p in partitions(n-i, i):
            yield (i,)+p


def direct(p):
    """Integer numerator over 3 times total mass to the fourth power."""
    total = sum(p)
    value = 0
    for tup in combinations_with_replacement(range(len(p)), 3):
        i, j, k = tup
        score = max(abs(total*tup.count(h)-3*q) for h, q in enumerate(p))
        mult = 1 if i == k else 3 if i == j or j == k else 6
        value += mult*p[i]*p[j]*p[k]*score
    return Q(value, 3*total**4)


def examples():
    # Directly enumerate triples, independently of the polynomial bounds.
    tested = 0
    extremal = 0
    for n in range(1, 19):
        for law in partitions(n, n):
            tested += 1
            g = Q(3, 8)-direct(law)
            p = [Q(t, n) for t in law]+[Q(0)]*4
            x, y, z, w = p[:4]
            require(g >= 0 and ((g == 0) == (p[:4] == [Q(1, 4)]*4)))
            extremal += (g == 0)
            if 3*x <= 1 and 3*(y+z+w) >= 2:
                A = sum((u-v)**2 for u, v in combinations(p[:4], 2))
                A += sum(p[4:])**3+sum(u*u for u in p[4:])
                require(A/8 <= g <= 3*A)
            elif abs(Q(1, 2)-x)+y <= Q(1, 6):
                B = (x-Q(1, 2))**2+sum(p[i]**2*sum(p[1:i+1]) for i in range(1, len(p)))
                require(B/16 <= g <= 6*B)
            else:
                require(g >= Q(1, 30000))
    print(f"Direct comparison on {tested} integer partitions through 18, {extremal} exact hits")


def main():
    tail_constants()
    leaves = 0
    for n, label in enumerate("ABCDE"):
        rows = [SMALL]+ORDER+([negate(CUTS[n-1])] if n else [])+[CUTS[n]]
        leaves += region_check(label, rows, lambda v: low(v, n))
    rows = ORDER+[negate(SMALL), CUTS[-1]]
    leaves += region_check("F", rows+[(-1, 3, -3, 0, 0)], high)
    leaves += region_check("G", rows+[(2, -3, -3, 0, 0), (1, -3, 3, 0, 0)], high)
    print(f"Three-draw stability verified on {leaves} terminal simplices")
    examples()


if __name__ == "__main__":
    main()
