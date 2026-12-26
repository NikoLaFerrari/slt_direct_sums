#!/usr/bin/env python3
"""Exact arithmetic checks for Exact attainment after one observation."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd


def val(x, p):
    assert x > 0
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def denominator():
    ct = 0
    for h in range(3, 70):
        for m in (2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 21, 25, 30, 32, 49, 100):
            for c in (0, 1):
                n = h+c
                C = sum(comb(h, j)*comb(n, j)*m**(h-j) for j in range(h+1))
                if c:
                    assert C == n*sum(Q(comb(h, k)**2*m**k, k+1) for k in range(n))
                d = Q(2*C, m**h).denominator
                if not c or gcd(n, m) == 1:
                    assert d == m**h//gcd(2, m)
                for p in (2, 3, 5, 7):
                    if m%p:
                        continue
                    if p > 2:
                        assert d % p == 0
                    if not c:
                        assert val(C, p) == 0
                    elif p > 2 or m%4 == 0:
                        assert val(C, p) == val(n, p)
                    elif m == 2:
                        assert val(C, p) == (0 if n%2 else 3*val(n, p)-1)
                ct += 1
    print("Denominator and valuation cases", ct)


def distributions():
    ct = 0
    for m in range(2, 8):
        for h in range(1, 5):
            g = [2]*(m//2)+[1]*(m%2)+[0]*(m//2)
            for x in range(m):  # sum of the labels seen
                for flip in range(2):
                    def density(w):
                        t = g[(x+sum(w))%m]
                        return 2-t if flip else t
                    f = [density(w) for w in product(range(m), repeat=h)]
                    assert sum(f) == m**h
                    assert f.count(2) == m**(h-1)*(m//2)
                    assert f.count(1) == m**(h-1)*(m%2)
                    assert len(f)-f.count(0) == m**(h-1)*((m+1)//2)
                    for w in product(range(m), repeat=h-1):
                        assert sum(density(w+(t,)) for t in range(m)) == m
                    ct += 1
                # Odd r, smaller central sets have h+1 unobserved values.
                for w in product(range(m), repeat=h):
                    assert sum((x+sum(w)+t)%m == 0 for t in range(m)) == 1
                if m%2 == 0:
                    d = m**h // 2
                    for bit in (0, 1):
                        assert sum((x+sum(w))%2 == bit
                                   for w in product(range(m), repeat=h)) == d
                ct += 1
    print("Central distributions and line sums", ct)


def score(r, k, l, m):
    # Condition on a k-set. Count l-sets meeting it in i positions.
    return sum(comb(k,i)*comb(r-k,l-i)*(Q(1,m**(k-i))+Q(1,m**(l-i)))
               for i in range(min(k,l)+1))/(2*comb(r,l))


def levels():
    ct = 0
    for h in (3, 4, 5, 9, 19, 30, 50, 51, 60, 120, 151):
        for c in (0,1):
            n, r = h+c, 2*h+c
            for m in (2, 3, 4, 5, 8, 9, 20, 2000, 100000):
                F = score(r,h,h,m)
                w = [comb(h,j)*comb(n,j)*m**(h-j) for j in range(h+1)]
                assert Q(sum(w), m**h*comb(r,h)) == F <= Q(3,4)**h
                u = Q(sum(j*t for j,t in enumerate(w)), sum(w))
                u2 = Q(sum(j*j*t for j,t in enumerate(w)), sum(w))
                assert u2 <= u*u+u
                assert (m-1)*u2 + (h+n)*u == h*n
                down = sum(Q(t*(n+1)**2*(h-j), h*h*(n+1-j))
                           for j,t in enumerate(w))/sum(w)
                up = Q(1+m, 2*m)*(1+(m-1)*u/n)
                assert down == score(r,h-1,h-1,m)/F
                assert up == score(r,h,h+1,m)/F
                if h >= 50:
                    assert u > Q(11*n,10*(m+1))
                    assert down >= 1+Q(1,8*h) and up >= Q(41,40)
                ct += 1
    print("Level ratios", ct)


def partners():
    ct = 0
    for h in range(1, 7):
        r = 2*h+1
        for k in (h,h+1):
            S = set(range(k))
            count = 0
            for T in combinations(range(r), r-k):
                big = max(len(S.difference(T)),len(set(T)-S)) >= h
                assert big == (len(S.intersection(T)) <= 1)
                count += int(big)
                ct += 1
            assert count == 1+h*(h+1)
    print("Mixed central pairs with one set fixed", ct)


def cutoffs():
    h = 50
    assert Q(121,100)*Q(h+1,8*h)+Q(11,10*h)+Q(11*(2*h+1),30*h) < 1
    h = 120
    assert 2*Q(5,6)**(2*h) <= Q(1,64*h)
    assert 8*(1+h*(h+1))*Q(3,4)**(h//2) < Q(1,41)
    assert Q(h+1,h)**4*Q(3,4) < 1
    h = 600
    s0 = Q(707,1000)
    assert s0*s0 < Q(1,2) and 2*((1+s0)/2)**4 > Q(106,100)
    assert Q(106,100)**h > 40000*98304*h*h
    assert Q(106,100)*Q(h,h+1)**3 > 1
    print("Cutoffs 50, 120, 600 passed")


if __name__ == "__main__":
    denominator()
    distributions()
    levels()
    partners()
    cutoffs()
