#!/usr/bin/env python3
"""Rational enclosures for Why randomized summaries can still cost too much."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


class I:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        assert self.lo <= self.hi

    def __add__(self, y):
        y = box(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-box(y))

    def __rsub__(self, y):
        return box(y) + (-self)

    def __mul__(self, y):
        y = box(y)
        p = [a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        assert y.lo*y.hi > 0
        return self*I(1/y.hi, 1/y.lo)

    def __rtruediv__(self, y):
        return box(y)/self

    def __pow__(self, n):
        assert isinstance(n,int) and n >= 0
        if n == 0:
            return I(1)
        if n%2 or self.lo >= 0:
            return I(self.lo**n,self.hi**n)
        return I(0 if self.hi >= 0 else self.hi**n,
                 max(self.lo**n, self.hi**n))

    def root(self):
        scale = 10**18
        def lower(x):
            return isqrt(x.numerator*scale**2//x.denominator)
        v = I(Q(lower(self.lo), scale),Q(lower(self.hi)+1,scale))
        assert v.lo**2 <= self.lo <= self.hi <= v.hi**2
        return v

    def contains(self, point):
        return self.lo <= Q(point) <= self.hi

    def check(self, name, lo, hi):
        assert Q(lo) < self.lo <= self.hi < Q(hi), name
        print(lo, "<", name, "<", hi)


def box(x):
    return x if isinstance(x,I) else I(x)


def constants():
    q = I(".83928675", ".83928676")
    poly = lambda z: z**3 + 2*z**2 - 2
    assert poly(q.lo) < 0 < poly(q.hi)
    p = 1-q
    D = 1-q*q
    theta = D/(1+p*q)
    rho = q*q/(1+q)
    theta.check("theta", ".2604", ".2605")
    rho.check("rho", ".3829", ".3830")
    assert (p**2-D**3).contains(0)
    return p, q, D, theta, rho


def moment(p, q, D, theta, rho, union):
    lam = 1/(1+q) if union else p
    b = 0 if union else 1
    m = []
    for T,U,V in product(range(2),repeat=3):
        if T and not U and not V:
            continue
        pr = (theta/D if T else 1-theta)*(p if U else q)*(p if V else q)
        X,Y,Z = (U,V,T) if union else (T,U,V)
        W = X|Y if union else X & (1-Y)
        A = (X-lam)*(Z-lam)/(b-lam)**2 - int(W==b)
        m.append((pr, X, Y, Z, W, A))
    assert len(m) == 7
    assert sum(t[0] for t in m).contains(1)
    for k in (1,2,3):
        assert (sum(t[0] for t in m if t[k])-theta).contains(0)
    for x,y in product(range(2), repeat=2):
        part = [t for t in m if t[1]==x and t[2]==y]
        assert part
        w = part[0][4]
        expected = b if w==b else lam
        assert sum(t[0]*(t[3]-expected) for t in part).contains(0)
    for w in (0,1):
        expected = b if w==b else lam
        assert sum(t[0]*(t[1]-expected) for t in m if t[4]==w).contains(0)
    assert (sum(t[0]*(t[1]-theta)*(t[3]-theta) for t in m)
            -theta*(1-theta)*rho).contains(0)
    assert sum(t[0]*t[5] for t in m).contains(0)
    v = sum(t[0]*t[5]**2 for t in m)
    if union:
        v.check("union second moment", ".3374", ".3375")
    else:
        v.check("residual second moment", ".0323", ".0324")
    assert all(-5 < t[5].lo <= t[5].hi < 5 for t in m)


def amplify(p, q, theta, rho):
    # z=1+iu with u the conditional standardized bit divided by sqrt(3)
    scale = (3*theta*(1-theta)).root()
    pairs = [(1-theta,(p-theta)/scale),
             (theta*q/(1+q), -theta/scale),
             (theta/(1+q), (1-theta)/scale)]
    m1 = sum(w*(1+u*u).root() for w,u in pairs)
    re = sum(w*(1-u*u)/(1+u*u).root() for w,u in pairs)
    im = sum(w*(2*u)/(1+u*u).root() for w,u in pairs)
    m1.check("M1", "1.0690", "1.0691")
    re.check("Re M2", ".8252", ".8254")
    im.check("Im M2", "-.0721", "-.0719")
    assert (re*re+im*im).hi < (m1*Q(9,10)).lo**2
    ratio = m1/(1+rho/3).root()
    ratio.check("M1 / sqrt(1+rho/3)", "1.00674", "1.00676")
    r = 900
    assert Q("1.0067")**r > 407 and Q("0.9")**r < Q(1,50)
    assert Q("0.49")*407 - 2 > 195 and 2+Q("2.4")*isqrt(r) == 74
    assert Q(195,74)**2 > 6
    assert rho.hi**2 < Q("0.15")
    assert Q(r*(r-1),18)*rho.lo**2 > 1
    assert Q("2.155")**r < 2**1100
    assert (1+2/I(3).root()).hi < Q("2.155")
    assert 4*2**3330*10 < 2**5000
    print("All 900-coordinate comparisons passed.")


if __name__ == "__main__":
    pars = constants()
    for role in (False,True):
        moment(*pars, union=role)
    p, q, _, theta, rho = pars
    amplify(p,q,theta,rho)
