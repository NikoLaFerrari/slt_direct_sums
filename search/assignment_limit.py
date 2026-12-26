"""Evaluate the limiting coverage profile. Standard library only.

Float values illustrate the convex arcs and their common tangents.
The proofs of the formulas and the thresholds do not rely on float output.
"""
from functools import lru_cache
from math import exp, floor, log, log1p


def bisect(func, lo, hi):
    """Bracket for an increasing function taking the value zero."""
    assert func(lo) <= 1e-13 and func(hi) >= -1e-13
    for _ in range(60):
        m = (lo + hi) / 2
        if func(m) < 0:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


def d(b, x):
    return -log1p(-b*exp(-x))


def h(b, x):
    return b/(exp(x)-b)


def g(b, x):
    return x*x*h(b,x)


@lru_cache(None)
def peak(b):
    w = bisect(lambda x: x*h(b,x)-d(b,x), log(2), 1.)
    return w, w*d(b,w)


def logf(b, k, t):
    return -k*d(b,k/t)


@lru_cache(None)
def tangent(b, k):
    """Return left contact, crossing, right contact, normalized positive slope.

    Function values and slopes in this routine are divided by exp(-k*d(w)).
    """
    assert k >= 1
    w, kap = peak(b)
    l, r = k/w, (k+1)/w
    top = k*d(b,w)

    def cost(j, t):
        return exp(top+logf(b,j,t))

    def point(j, slope):
        def derivative(t):
            return slope-cost(j,t)*g(b,j/t)
        if derivative(l) >= 0:
            return l
        if derivative(r) <= 0:
            return r
        return bisect(derivative, l, r)

    def diff(slope):
        u, v = point(k,slope), point(k+1,slope)
        return cost(k+1,v)-cost(k,u)+slope*(v-u)

    slope = bisect(diff, kap*exp(-d(b,w)), kap)
    u, v = point(k,slope), point(k+1,slope)
    cross = bisect(lambda t: logf(b,k,t)-logf(b,k+1,t),l,r)
    assert l < u < cross < v < r
    assert min(u/k, v/(k+1)) >= 1 - 1e-11
    return u, cross, v, slope


def profile(b, t):
    """Return log success, ratio of minus derivative to value, support mix.

    Each term of the mix is (fraction of test mass, test size, local ratio).
    """
    assert .5 <= b <= 1 and t >= 0
    w, kap = peak(b)
    if t <= 1:
        slope = b/exp(1)
        return log1p(-t*slope), slope/(1-t*slope), [(1-t,0,0.),(t,1,1.)]
    k = floor(w*t)
    if k:
        u, _, v, slope = tangent(b,k)
        if u < t < v:
            a = (v-t)/(v-u)
            value = exp(logf(b,k,u)+k*d(b,w))-slope*(t-u)
            return log(value)-k*d(b,w), slope/value, [(a,k,u),(1-a,k+1,v)]
        k += (t>=v)
    else:
        k = 1
    return logf(b,k,t),g(b,k/t),[(1.,k,t)]


def intercept(b,t):
    logH,ratio,_ = profile(b,t)
    return exp(logH)*(1+t*ratio)


def cutoff(b):
    return bisect(lambda t: .5-intercept(b,t),1.,10.)


def check():
    count = 0
    for b in [.5,2/3,.75,.9,.99,1.]:
        w, kap = peak(b)
        for k in range(1,11):
            a,x,c,slope = tangent(b,k)
            for i in range(41):
                t = (k+i/40)/w
                val, ratio, mix = profile(b,t)
                target = sum(p*exp(logf(b,j,s)) for p,j,s in mix)
                assert abs(target*exp(-val)-1)<1e-10
                assert abs(sum(p*s for p,_,s in mix)-t)<1e-10
                assert -kap*t-1e-12 <= val <= min(logf(b,j,t) for j in range(1,15))+1e-12
                if a<t<c:
                    assert abs(g(b,k/a)*exp(logf(b,k,a)-val)-ratio)<1e-10
                count+=1
        print("b %.8f  w %.9f  kappa %.9f  intercept=1/2 at %.9f" %
              (b,w,kap,cutoff(b)))
        print(" first three (left contact, crossing, right contact)")
        for k in (1,2,3):
            print("  %.9f %.9f %.9f" % tangent(b,k)[:3])
    print("Numerical profile evaluations",count)


if __name__ == "__main__":
    check()

