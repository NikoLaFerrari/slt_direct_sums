#!/usr/bin/env python3
"""Upper certificates for the three-draw test. Only Python integers are used.

Variable laws can be sorted in the unbounded case. In the finite-row
cases the coordinates are the probabilities of observing the listed rows.
An exception is the six-row case, reduced by symmetry as explained below.
"""
import argparse
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import lcm


def require(condition):
    if not condition:
        raise ArithmeticError("invalid simplex certificate")


def products(m, k):
    return tuple(combinations_with_replacement(range(m), k))


def multiplicity(i, j, k):
    return 1 if i == k else 3 if i == j or j == k else 6


def finite_terms(rows):
    """Terms (a,b,c,F) mean x[a] x[b] x[c] F(x), with F three times a score."""
    y = tuple(tuple(map(int, row)) for row in rows.split())
    cols = tuple(zip(*y))
    terms = products(len(y), 3)
    counts = [tuple(col[i]+col[j]+col[k] for col in cols) for i, j, k in terms]

    def values(x, d, small):
        mu = [3*sum(p*z for p, z in zip(x, col)) for col in cols]
        return tuple(multiplicity(*t)*max(abs(d*c-b) for c, b in zip(cnt, mu))
                     for t, cnt in zip(terms, counts))

    return terms, values


def head_terms(h):
    """First h masses, one trial tail mass v, total tail mass t, t-v, t+v."""
    v, t, g, u = range(h, h+4)
    triples, pairs = products(h, 3), products(h, 2)
    terms = (triples + tuple((i, j, t) for i, j in pairs)
             + tuple((i, t, g) for i in range(h))
             + tuple((i, t, v) for i in range(h))
             + ((t, g, u), (t, v, g), (t, v, v)))

    def values(x, d, small):
        a = tuple(3*p for p in x)
        w = [multiplicity(*r)*max(abs(d*r.count(k)-a[k]) for k in range(h))
             for r in triples]
        for i, j in pairs:
            score = max(abs(d*((i == k)+(j == k))-a[k]) for k in range(h))
            w.append((3 if i == j else 6)*max(score, d-a[v]))
        extra = [a[int(i == 0)] for i in range(h)]   # largest missed head
        w.extend(3*max(d, a[i]-d, e) for i, e in enumerate(extra))
        w.extend(3*max(2*d-a[v], e) for e in extra)
        # Each choice for 'bump' is an upper bound on the same excess.
        bump = d-a[v] if small else max(0, 2*d-a[v]-a[0])
        w.extend((max(d, a[0]), 3*bump, 3*d-a[v]))
        require(len(w) == len(terms))
        return tuple(w)

    return terms, values


def prove(title, num, den, rows=None, h=6, stability=False):
    """Test the 24-term symmetrization of each polarized coefficient."""
    infinite = rows is None
    edge = rows == '100 010 001 110 101 000'
    if infinite:
        terms, values = head_terms(h)
        n = h+2
    else:
        terms, values = finite_terms(rows)
        n = len(rows.split())
    tr = products(n, 3)
    qu = products(n, 4)
    leaves = core = deepest = 0

    # Store every vertex with its own denominator. An extra variable is
    # appended for t, then t-v and t+v, in the unbounded calculation.
    points, scale, ids = [], [], {}

    def add(x, d):
        while d % 2 == 0 and not any(p % 2 for p in x):
            d //= 2
            x = tuple(p//2 for p in x)
        key = x, d
        if key not in ids:
            ids[key] = len(points)
            points.append(x)
            scale.append(d)
        return ids[key]

    def half(a, b):
        d = lcm(scale[a], scale[b])
        return add(tuple(i*(d//scale[a])+j*(d//scale[b]) for i, j in zip(points[a], points[b])), 2*d)

    @lru_cache(12000)
    def distance(a, b):
        u, v = scale[a], scale[b]
        return sum((i*v-j*u)**2 for i, j in zip(points[a][:n-1 if infinite else n],
                                                  points[b][:n-1 if infinite else n])), (u*v)**2

    @lru_cache(8192)
    def weight(a, small):
        return values(points[a], scale[a], small)

    @lru_cache(32768)
    def triple(a, b, c):
        x, y, z = points[a], points[b], points[c]
        return tuple(x[i]*(y[j]*z[k]+y[k]*z[j]) + y[i]*(x[j]*z[k]+x[k]*z[j])
                     + z[i]*(x[j]*y[k]+x[k]*y[j]) for i, j, k in terms)

    @lru_cache(100000)
    def polarized(a, b, c, r, small):
        return sum(i*j for i, j in zip(triple(a, b, c), weight(r, small)))

    def near_four(r):
        p, d = points[r], scale[r]
        return 3*p[0] <= d and 3*sum(p[1:4]) >= 2*d

    def near_half(r):
        p, d = points[r], scale[r]
        return 3*(p[0]-p[1]) >= d and 3*(p[0]+p[1]) <= 2*d

    def in_box(r):
        # Weights of 100,010,001,110,101,000. Either order of the
        # last two column marginals is allowed throughout this box.
        p, d = points[r], scale[r]
        b, c = p[1]+p[3], p[2]+p[4]
        return (3*min(b, c) >= d and 12*max(b, c) <= 5*d and
                32*max(abs(p[0]-p[5]), abs(p[1]-p[3]), abs(p[2]-p[4])) <= d)

    def branch(V, depth=0):
        nonlocal leaves, core, deepest
        deepest = max(deepest, depth)
        require(depth < 100)
        if edge and all(map(in_box, V)):
            core += 1
            return
        if infinite and (all(map(near_half, V)) or (stability and all(map(near_four, V)))):
            core += 1
            return
        d = lcm(*(scale[r] for r in V))
        small = infinite and 3*sum(points[r][0]*(d//scale[r]) for r in V) <= n*d
        units = [d//scale[r] for r in V]
        # Six permutations of the three linear factors, then four choices
        # of the fourth factor. Values of the fourth factor carry a 3.
        Q = {}
        for i, j, k in tr:
            a, b, c = sorted((V[i], V[j], V[k]))
            Q[i, j, k] = [polarized(a, b, c, r, small) for r in V]
        worst = -1
        for i, j, k, l in qu:
            value = (Q[i, j, k][l]+Q[i, j, l][k]+Q[i, k, l][j]+Q[j, k, l][i])
            value *= units[i]*units[j]*units[k]*units[l]
            if value > worst:
                worst, indices = value, (i, j, k, l)
        if den*worst <= 72*num*d**4:
            leaves += 1
            return
        best, div = 0, 1
        if edge and all(in_box(V[i]) for i in indices):
            indices += tuple(i for i, r in enumerate(V) if not in_box(r))
        if stability:
            # A maximizing face may lie entirely inside a direct region.
            # In that case include all vertices outside it in the split.
            for inside in (near_four, near_half):
                if all(inside(V[i]) for i in indices):
                    indices += tuple(i for i, r in enumerate(V) if not inside(r))
                    break
        for i, j in permutations(indices, 2):
            if i < j:
                x, y = distance(V[i], V[j])
                if x*div > y*best:
                    best, div, left, right = x, y, i, j
        require(best > 0)
        mid = half(V[left], V[right])
        for r in (left, right):
            branch(V[:r]+(mid,)+V[r+1:], depth+1)

    if infinite:
        root = []
        for j in range(h+2):
            d = max(1, j)
            x = tuple(int(i < j) for i in range(h+1))
            t = d-sum(x[:h])
            root.append(add(x+(t, t-x[h], t+x[h]), d))
        branch(tuple(root))
    elif edge:
        # The missing edge is 011,111. Complement the first bit and
        # interchange the last two. Sort probabilities up to this group.
        group = []
        order_rows = rows.split()
        for flip in range(2):
            for swap in range(2):
                group.append(tuple(order_rows.index(str(int(t[0]) ^ flip) +
                                   (t[2]+t[1] if swap else t[1:])) for t in order_rows))
        for order in permutations(range(6)):
            if all(order <= tuple(g[i] for i in order) for g in group):
                branch(tuple(add(tuple(int(i in order[:j]) for i in range(6)), j)
                             for j in range(1, 7)))
    elif n == 6:
        # Six nonconstant triples. Permute the bits and complement all
        # three together. A largest row can be put first, and the second
        # singleton can be at least as likely as the third singleton.
        require(rows == "100 010 001 011 101 110")
        for tail in permutations(range(1, 6)):
            if tail.index(1) < tail.index(2):
                order = (0,)+tail
                branch(tuple(add(tuple(int(i in order[:j]) for i in range(6)), j)
                             for j in range(1, 7)))
    else:
        branch(tuple(add(tuple(int(i == j) for i in range(n)), 1) for j in range(n)))
    print(f"{title} <= {num}/{den}, {leaves} polynomial leaves, {core} analytic leaves, "
          f"depth {deepest}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stability", action="store_true",
                        help="also verify the strict bound outside both neighborhoods")
    parser.add_argument("--precision", action="store_true",
                        help="include the three refinements for the sharp error threshold")
    args = parser.parse_args()
    prove("two cells and blank", 8, 25, "00 01 10")
    prove("three cells and blank", 7, 20, "000 100 010 001")
    prove("square", 1, 3, "00 01 10 11")
    prove("five rows", 187, 500, "000 100 010 001 011")
    prove("six rows", 187, 500, "100 010 001 011 101 110")
    prove("arbitrary cells", 3, 8)
    if args.stability:
        prove("outside the two neighborhoods", 11249, 30000, h=7, stability=True)
    if args.precision:
        prove("five rows, refined", 9331, 25000, "000 100 010 001 011")
        prove("six rows, refined", 9331, 25000, "100 010 001 011 101 110")
        prove("missing edge outside box", 1507, 4000, "100 010 001 110 101 000")
