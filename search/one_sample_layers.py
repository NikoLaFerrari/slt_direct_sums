"""Exact checks for One sample in the partial-assignment product.

Run with Python 3.10+ and the standard library. The proof uses no enumeration.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random


@lru_cache(None)
def law(r, k, l):
    """Intersection of independent uniform k- and l-sets in [r]."""
    return tuple((j, Q(comb(k, j) * comb(r-k, l-j), comb(r, l)))
                 for j in range(max(0, k+l-r), min(k, l)+1))


@lru_cache(None)
def H(r, k, l, t):
    return sum(p*t**j for j, p in law(r, k, l))


def sym(r, k, l, a):
    return sum(p*(a**(k-j)+a**(l-j))/2 for j, p in law(r, k, l))


def certificate(r, a):
    k = r//2
    b = sym(r, k, k, a)
    v = [0]*(r+1)
    if r % 2:
        c = min(b, (b+sym(r, k, k+1, a))/2)
        v[k], v[k+1] = 1, -1
        if r == 3:
            v[0], v[3] = 2, -2
        return c, b-c, v
    v[0], v[-1] = 1, -1
    return b, max(Q(0), b-sym(r, 0, r, a)), v


def positive(A):
    """Exact symmetric elimination. A zero pivot fails this strict check."""
    n = len(A)
    assert all(A[i][j] == A[j][i] for i in range(n) for j in range(i))
    for k in range(n):
        d = A[k][k]
        assert d > 0
        for i in range(k+1, n):
            f = A[i][k]/d
            for j in range(k+1, n):
                A[i][j] -= f*A[k][j]


def tilt(r, t):
    R = range(1, r)
    W = []
    for k in R:
        row = []
        for l in R:
            h = H(r, k, l, t)
            m = sum(j*p*t**j for j, p in law(r, k, l))/h
            w = m-Q(k*l, r)
            var = sum((j-m)**2*p*t**j for j, p in law(r, k, l))/h
            # Logarithmic derivative and the two transposition formulas.
            assert -var == (w*w + (Q(2*k*l, r)-k-l-r/(t-1))*w
                            + Q(k*(r-k)*l*(r-l), r*r))
            assert w/(r-1) == (Q(k*(r-k)*l*(r-l), r**2*(r-1)**2)
                                * (t-1) * H(r-2, k-1, l-1, t)/h)
            row.append(w)
        W.append(row)
    positive(W)
    if r > 6:
        return
    # Remove the r-dimensional nullspace of the normalized matrix.
    # Take the empty set and, on each nonempty layer, all contrasts
    # with a chosen representative.
    def B(x, y):
        return t**(x & y).bit_count()/H(r, x.bit_count(), y.bit_count(), t)
    contrasts = [[(0, 1)]] + [[(x, 1), ((1 << x.bit_count())-1, -1)]
                              for x in range(1, 1 << r) if x & (x+1)]
    assert len(contrasts) == (1 << r)-r
    positive([[sum(dx*dy*B(x, y) for x, dx in u for y, dy in v)
               for u in contrasts] for v in contrasts])


def check_layers():
    counts = [0, 0, 0]
    for r in range(1, 19):
        for a in map(Q, ['0', '1/19', '1/4', '1/3', '2/5', '7/17',
                         '5/12', '4/9', '1/2']):
            c, d, v = certificate(r, a)
            k0 = r//2
            mix = r == 1 or (r == 3 and a > 0) or (r == 5 and a*a+2*a > 1)
            assert c == ((sym(r, k0, k0, a)+sym(r, k0, r-k0, a))/2
                         if mix else sym(r, k0, k0, a))
            assert 0 < c <= 1 and d >= 0
            for k, l in product(range(r+1), repeat=2):
                e = sym(r, k, l, a)
                rem = e - c - d*v[k]*v[l]
                assert rem >= 0, (r, a, k, l, rem)
                if k == l and k not in (k0, r-k0):
                    assert rem > 0
                counts[0] += 1
            if r >= 2 and a > 0:
                tilt(r, 1/a)
                counts[1] += 1
                counts[2] += r <= 6
        H.cache_clear()
    for k, value in [(3, Q(3, 8)), (4, Q(39, 16)), (5, Q(287, 32))]:
        assert sum(Q(comb(k, j)**2, 2**j)*(Q(k+1, j+1)-2)
                   for j in range(k+1)) == value
    print("Layer inequalities, covariance and full matrix checks:", *counts)


def direct():
    rng = Random(158247)
    count = 0
    for r in range(1, 9):
        for a in map(Q, ['0', '1/2', '1/3', '1/5']):
            c, d, v = certificate(r, a)
            k = r//2
            opt = [x for x in range(1 << r)
                   if x.bit_count() == k or (d and r%2 and x.bit_count() == k+1)]
            def val(xs):
                return sum(a**(x & ~y).bit_count() for x, y in product(xs, repeat=2))/len(xs)**2
            assert val(opt) == c
            count += 1
            for _ in range(20):
                assert val(rng.choices(range(1 << r), k=rng.randrange(1, 18))) >= c
                count += 1
    print("Direct subset sums:", count)


def row_valuations():
    def v2(v):
        assert v
        return (v & -v).bit_length() - 1
    # Compute C using its positive binomial sum and D by the central
    # Delannoy recurrence, independently of the valuation proof.
    d0, d = 1, 3
    for n in range(1, 513):
        c = t = n
        for j in range(1, n):
            t, rem = divmod(t * 2*(n-j)**2, j*(j+1))
            assert rem == 0
            c += t
        assert d+d0 == 4*c
        assert v2(c) == (3*v2(n)-1 if n % 2 == 0 else 0)
        if n >= 4:
            assert (v2(c) >= n-2) == (n in (4, 8))
        new_d, rem = divmod(3*(2*n+1)*d - n*d0, n+1)
        assert not rem
        d0, d = d, new_d
    print("Central coefficient and valuation identities:", n)


def deterministic_rows():
    rng = Random(271828)
    count = vectors = 0
    for m, r in [(3, 2), (3, 4), (3, 5), (4, 4), (5, 2)]:
        h = r//2
        layers = [s for s in range(1 << r) if s.bit_count() == h]
        n = len(layers)
        mu = 2*n*certificate(r, Q(1, m))[0]
        lower = comb(r-h, h) * Q(m-2, m-1)**2 * Q(m-1, m*m)**h
        for kind in range(3):
            values = {}
            rows = []
            for word in product(range(m), repeat=r):
                matrix = []
                for s in layers:
                    x = tuple(word[i] for i in range(r) if (s >> i) & 1)
                    row = []
                    for t in layers:
                        ids = [i for i in range(r) if ((t & ~s) >> i) & 1]
                        if (s, x, t) not in values:
                            if kind == 0:
                                guess = (0,)*len(ids)
                            elif kind == 1:
                                guess = x[:len(ids)]
                            else:
                                guess = tuple(rng.randrange(m) for i in ids)
                            values[s, x, t] = guess
                        row.append(int(values[s, x, t] == tuple(word[i] for i in ids)))
                    matrix.append(row)
                sums = [sum(a)+sum(b) for a,b in zip(matrix, zip(*matrix))]
                p = [Q(1, v) for v in sums]
                score = sum(p[i]*p[j]*matrix[i][j] for i,j in product(range(n), repeat=2))
                assert 2*score <= sum(p)
                rows.extend(sums)
                vectors += 1
            assert Q(sum(rows), len(rows)) == mu
            variance = Q(sum(v*v for v in rows), len(rows)) - mu**2
            assert variance >= lower
            assert sum(Q(1, v) for v in rows)/len(rows) >= 1/mu+variance/(2*n*mu*mu)
            count += 1
    print("Variance bounds and inverse-weight tests:", count, vectors)


def signed_pairs():
    """Compute one row of the Gram matrix directly, by symmetry at each distance."""
    for h in (3, 7):
        n = comb(2*h+1, h)
        mean = row = Q(0)
        tested = 0
        # The base set is range(h). A matching pairs those vertices into
        # the h+1 other points, encoded by a permutation ending at the spare.
        for j in range(h+1):
            target = set(range(j, h+j))
            total = 0
            for order in permutations(range(h, 2*h+1)):
                sign = 1
                for a, b in enumerate(order[:-1]):
                    if (a in target) == (b in target):
                        sign = 0
                        break
                    if b in target:
                        sign = -sign
                total += sign
                tested += 1
            H = Q(total, factorial(h+1))
            assert H == Q((-1)**j, comb(h+1, j))
            avg = Q(2*comb(h, j)*comb(h+1, j), 2**j)
            row += avg
            mean += H*avg
        assert mean*n == Q(n, 2**(h-1))
        assert (n, row) == ((35, 24) if h == 3 else (6435, 1228))
        print("Signed matching comparisons:", 2*h+1, tested, "row", row, "mean", n*mean)

        # Independently enumerate all possible component sizes. Numerical
        # restrictions only, no assumption that all listed sizes can occur.
        d = int(row)
        allowed = {}
        for length in range(d//2, n+1):
            if Q(length, d).denominator <= 4:
                allowed[length] = [None]
            else:
                deg = [i for i in range(1, d//2+1)
                       if length % i == length % (d-i) == 0]
                if deg:
                    allowed[length] = deg

        def splits(left, low):
            if not left:
                yield ()
            for size in allowed:
                if low <= size <= left:
                    for part in splits(left-size, size):
                        yield (size,) + part

        count = 0
        weakest = n
        for partition in splits(n, 1):
            count += 1
            lower = 0
            for length in partition:
                if length % (2 if h == 3 else 307) == 0:
                    continue
                assert None not in allowed[length]
                i = max(allowed[length])
                assert i <= (3 if h == 3 else 6)
                assert length >= (21 if h == 3 else 1222)
                lower = max(lower, length*(1-Q(i-1, h+1)))
            assert lower > mean*n
            weakest = min(weakest, lower)
        assert count == (1 if h == 3 else 32)
        print("Size partitions:", count, "lowest single-component bound", weakest)


def negative_forms():
    """Exact Schur reduction on small integer matrices, including singular ones."""
    def test(G):
        n = len(G)
        # basis[i] represents residual i in the original coordinates.
        basis = [[Q(i == j) for j in range(n)] for i in range(n)]
        S = [[Q(t) for t in row] for row in G]
        active = set(range(n))
        while True:
            i = next((i for i in active if S[i][i] > 0), None)
            if i is None:
                break
            active.remove(i)
            for k in active:
                if not S[k][i]:
                    continue
                c = S[k][i]/S[i][i]
                for j in active:
                    S[k][j] -= c*S[i][j]
                for j in range(n):
                    basis[k][j] -= c*basis[i][j]
        i = next((i for i in active if S[i][i] < 0), None)
        if i is not None:
            v = basis[i]
            which = 1
        else:
            pair = next(((i, j) for i in active for j in active if S[i][j]), None)
            if not pair:
                return 0
            i, j = pair
            sign = 1 if S[i][j] < 0 else -1
            v = [x+sign*y for x, y in zip(basis[i], basis[j])]
            which = 2
        q = sum(v[i]*v[j]*G[i][j] for i in range(n) for j in range(n))
        assert q <= -max(x*x for x in v)/(4*(n+1)**7)
        return which

    counts = [0, 0, 0]
    for n, cap in ((5, 1), (4, 2)):
        indices = list(combinations(range(n), 2))
        G = [[2*int(i == j) for j in range(n)] for i in range(n)]
        for a in product(range(cap+1), repeat=len(indices)):
            for (i, j), v in zip(indices, a):
                G[i][j] = G[j][i] = v
            counts[test(G)] += 1
    assert min(counts) > 0
    print("Schur tests, PSD, negative diagonal, nonzero cross term:", counts)



if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    check_layers()
    direct()
    row_valuations()
    deterministic_rows()
    signed_pairs()
    negative_forms()
    print("All checks passed.")
