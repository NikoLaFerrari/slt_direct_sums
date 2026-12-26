#!/usr/bin/env python3
"""Finite checks for How many complete words are needed after one observation?
Use the Python standard library. The printed transition values are illustrative.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, erfc, exp, lgamma, log, pi, sqrt
from random import Random


def omega(r, k, e):
    return Q(comb(e, k), comb(r, k))


def pairs():
    count = 0
    for r in range(1, 17):
        for m in (2, 3, 10, 100):
            for k in range(r+1):
                a, b = Q(1, m), Q(m-1, m)
                p = [comb(r-k, e-k)*a**(e-k)*b**(r-e) for e in range(k,r+1)]
                assert sum(p) == 1
                score = sum(t*omega(r, k, e) for e, t in enumerate(p, k))
                exact = Q(sum(comb(k, j)*comb(r-k, j)*a**j for j in range(k+1)),
                          comb(r, k))
                assert score == exact
                count += 1
    print("Size probabilities and level scores", count)


def nested():
    rng = Random(260032)
    steps = terms = 0
    for r in range(1,9):
        I = list(range(1 << r))
        w = [rng.randrange(10) for _ in I]
        mu = [Q(t,sum(w)) for t in w]
        lev = [[x for x in I if x.bit_count() == k] for k in range(r+1)]
        for k in range(r+1):
            f = {u:sum(mu[x] for x in lev[k] if x&~u==0)/omega(r,k,u.bit_count())
                 for u in I if u.bit_count()>=k}
            for u, t in f.items():
                e = u.bit_count()
                if e>k:
                    assert e*t == sum(f[u^(1<<i)] for i in range(r) if u>>i&1)
                    steps += 1
            for e in range(k,r+1):
                # Compute directly under a random enlargement given a row.
                cap = Q(5,2)
                q = {u:sum(mu[x] for x in I if x&~u==0) for u in lev[e]}
                val = sum(f[u]*min(cap,q[u]/omega(r,k,e)) for u in lev[e])/comb(r,e)
                direct = sum(mu[x]*sum(min(cap,q[u]/omega(r,k,e)) for u in lev[e] if x&~u==0)
                             for x in lev[k])/comb(r-k,e-k)
                assert direct == val >= sum(mu[x] for x in lev[k])**2
                terms += 1
    print("Nested expectations and clipped mean comparisons", steps, terms)


def clip():
    choices = (Q(0), Q(1,9), Q(2,3), Q(5), Q(113))
    ratios = (Q(1,20), Q(1), Q(29))
    ntest = cross = 0
    for n in range(1,4):
        K = 4*n*n
        for t in product(choices, repeat=n):
            z = sum(t)
            goal = z*z if z<=1 else 2*z-1
            for w in product(ratios, repeat=n):
                q = sum(x*y for x,y in zip(t,w))
                assert sum(x*min(K,q/y) for x,y in zip(t,w)) >= goal
                ntest += 1
    for r in range(3,13):
        for e in range(1,r):
            for i,j in combinations(range(e+1),2):
                k = omega(r,i,e)/omega(r,j,e)
                assert k >= Q(r-i,e-i)**(j-i)
                for u,v in product(choices,repeat=2):
                    assert v*min(k,v+k*u) >= k*min(1,u)*min(1,v)
                    cross += 1
    print("Within-group and across-group comparisons", ntest, cross)


def parameters(m):
    s=1/sqrt(m)
    b=1-s*s
    A=log((1+s)/s)
    h=log(1/s)
    B=A*b-h
    tau=.5*sqrt(s*b)
    lam=(s*h-(1-s)*log(1+s))/2
    return s,A,B,tau,lam
def opt(m,x):
    s,A,B,tau,lam=parameters(m)
    Phi=lambda t:erfc(-t/sqrt(2))/2
    a=1/(A*tau)
    def f(z):
        t=a*(x-B*z)
        return 4*(1-s)*z*Phi(t)-a*B*exp(-t*t/2)/sqrt(2*pi)
    l,u=0.,1.
    while f(u)<0:u*=2
    for _ in range(60):
        z=(l+u)/2
        if f(z)<0:l=z
        else:u=z
    return z,exp(2*(1-s)*z*z)*Phi(a*(x-B*z))

def band():
    # Compare exact log binomial weights with the central expansion at fixed offsets.
    # This is a floating point diagnostic, separate from the rational checks.
    def lc(n,k):
        return lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)
    for m in (2,3,4,10,25,100):
        s,A,B,sigma,lam=parameters(m)
        assert 0 < B < A*s*(1-s)
        z,y=opt(m,0.)
        print("m",m,"lambda %.9f bits %.9f z %.8f R(0) %.8f"%(lam,lam/log(2),z,y))
        r = 1000000
        rho = (1+s)/2
        for f,g in product((-.5,0,.5),repeat=2):
            k = round(r/2+f*sqrt(r))
            e = round(rho*r+g*sqrt(r))
            x, y = (k-r/2)/sqrt(r), (e-rho*r)/sqrt(r)
            p=lc(r-k,e-k)-(e-k)*log(m)+(r-e)*log(1-1/m)
            v=p+lc(e,k)-lc(r,k)
            approx=(r+1)*log(rho)-.5*log(s)-.5*log(2*pi*r*sigma*sigma)
            approx += 2*(1-s)*x*x-(y-(1-s*s)*x)**2/(2*sigma*sigma)
            assert abs(v-approx)<.5
            assert abs(p+lam*r-(log(1/s)*x-A*y)*sqrt(r))<30


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    pairs()
    nested()
    clip()
    band()

