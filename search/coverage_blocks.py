#!/usr/bin/env python3
"""Exact calculations for Two-coordinate blocks and the coverage exponent.
Python standard library. All checks use fractions, no optimization software.
"""
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, prod

S = (0, 1, 2, 4, 7)
B = dict(zip(S, (F(x, 100) for x in (46, 17, 17, 17, 3))))
mu = dict(zip(S, (F(x, 404989) for x in (128800, 76500, 76500, 76500, 46689))))

def elementary_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    terms = 18
    base = 2*sum(z**(2*i+1)/(2*i+1) for i in range(terms))
    error = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return base, base+error

@lru_cache(None)
def log_bounds(x, scale=10**12):
    assert x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    v, w = elementary_log(x)
    a, b = elementary_log(F(2))
    t, u = v+min(k*a, k*b), w+max(k*a, k*b)
    return F((t*scale)//1, scale), F(1+(u*scale)//1, scale)

def check_cost():
    assert sum(mu.values()) == sum(B.values()) == 1
    H = {x: sum(B[y]*B[z] for y,z in product(S,repeat=2) if x & ~(y|z) == 0) for x in S}
    assert [H[x] for x in (0,1,7)] == [1, F(36,100), F(591,10000)]
    Q = {(x,y,z): mu[x]*B[y]*B[z]/H[x] for x,y,z in product(S,repeat=3) if x & ~(y|z)==0}
    assert sum(Q.values()) == 1
    for i in range(3):
        assert all(sum(val for k,val in Q.items() if k[i]==x)==mu[x] for x in S)
    lo, hi = (sum(val*log_bounds(val/prod(mu[j] for j in k))[i]
                  for k,val in Q.items()) for i in range(2))
    assert F(70995,100000) < lo < hi < F(70996,100000)
    def poly(t):
        return t**3+2*t**2-2
    l, h = F(83928675,10**8), F(83928676,10**8)
    assert poly(l) < 0 < poly(h)
    # lambda(q) = q + sqrt((1-q)/(1+q)) at n=2,b=1.
    ll, hh = F(113488,100000), F(113489,100000)
    assert 0 < ll-l and (ll-l)**2 < (1-h)/(1+h)
    assert hh-h > 0 and (hh-h)**2 > (1-l)/(1+l)
    assert 6*log_bounds(ll)[0] > F(759,1000)
    assert 6*log_bounds(hh)[1] < F(760,1000)
    print("Optimal three-bit coupling has",len(Q),"positive cells")
    print("0.70995 < optimum cost < 0.70996, 0.759 < scalar allowance < 0.760")

@lru_cache(None)
def post(t):
    """X,Y conditionally independent given a t-thinning Z of X."""
    assert F(0) <= t <= F(1)
    J = {(x,z):mu[x]*t**z.bit_count()*(1-t)**((x^z).bit_count())
         for x in S for z in range(8) if z & ~x == 0}
    R = {z:sum(J.get((x,z),0) for x in S) for z in range(8)}
    P = {(x,y):sum(J.get((x,z),0)*J.get((y,z),0)/R[z] for z in R if R[z])
         for x,y in product(S,repeat=2)}
    assert sum(P.values())==1
    assert all(sum(P[x,y] for y in S)==mu[x] for x in S)
    return P

def tangent(t):
    P=post(t)
    Z,W = defaultdict(F), defaultdict(F)
    for (x,y),u in P.items():
        w=x&~y
        Z[x,w]+=u
        W[w]+=u
    out = {}
    for (x,y),u in P.items():
        w=x&~y
        u *= Z[x,w]/(mu[x]**2*mu[y]*W[w])
        out[x,y] = log_bounds(u, 10**4)[0]
    return out

def denom(t):
    x=1-t
    return (mu[0]+3*mu[1]*x+mu[7]*x**3)*(mu[1]+mu[7]*x*x)

def bernstein(f, lo, hi, d):
    """Recover Bernstein coefficients from d+1 exact values."""
    A=[]
    for i in range(d+1):
        u=F(i,d)
        A.append([comb(d,j)*u**j*(1-u)**(d-j) for j in range(d+1)]+[f(lo+u*(hi-lo))])
    for i in range(d+1):
        A[i]=[x/A[i][i] for x in A[i]]
        for j in range(d+1):
            if i!=j:
                A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
    vals = [row[-1] for row in A]
    for u in (F(1,13), F(4,17)):
        assert sum(vals[j]*comb(d,j)*u**j*(1-u)**(d-j) for j in range(d+1))==f(lo+u*(hi-lo))
    return vals

def check_retention():
    for lo,hi,t0 in [(F(0),F(1,5),F(1,5)),(F(1,5),F(3,5),F(43,100)),(F(3,5),F(1),F(7,10))]:
        G=tangent(t0)
        def poly(t):
            return denom(t)*(sum(w*G[k] for k,w in post(t).items())-F(78,100))
        coef=bernstein(poly,lo,hi,8)
        m=min(coef)
        print("Retention",lo,"to",hi,"with tangent at",t0,
              "minimum Bernstein coefficient times 10^6 exceeds",m*10**6//1)
        assert m>0

def check_two():
    count=0
    for masses in product(range(1,5),repeat=4):
        s,u,v,w=(F(x,sum(masses)) for x in masses)
        q,t=s+v,s+u
        for n,b in product((2,3,7),(F(1),F(1,2),F(2,3))):
            H=1-b*(q**n+t**n)+b*b*s**n
            counts=[1,0,0,0]
            for _ in range(n):
                nxt=[0]*4
                for i,j in product(range(4),repeat=2):
                    nxt[i|j]+=counts[i]*masses[j]
                counts=nxt
            direct=sum(ways*(1-b)**(2-i.bit_count()) for i,ways in enumerate(counts))/sum(masses)**n
            assert H==direct
            z=(n*w*s**(n-1)+n*(n-1)*s**(n-2)*(w*(u+v+w/2)+u*v))
            assert H>=z
            if s<=q*t or max(q,t) <= F(3*n,3*n+1):
                assert (1/s+1/u+1/v+1/w)*H > (n+1)*b*b*s**(n-1)
            f=(F(3),F(4),F(2),F(5))
            W=[s*f[0],u*f[1],v*f[2],w*f[3]]
            Q,T=q**(n-1),t**(n-1)
            h=(1,1-b*Q,1-b*T,1-b*(Q+T)+b*b*s**(n-1))
            G=[sum(W[i]*h[i&~y] for i in range(4)) for y in range(4)]
            assert G[0]*G[3]-G[1]*G[2] == b*b*(s**(n-1)*sum(W)*W[3]
                                                     -Q*T*(W[1]+W[3])*(W[2]+W[3]))
            count+=1
    print("Two-bit rational determinant and derivative tests",count)
    for n in range(2,41):
        q=F(3*n,3*n+1)
        assert (1-q**n)**(n+1) < (1-q**(n-1))**n
        t=F(1,3*n)
        assert (1+(n-1)*t)*(1+2*t)>1+F(1,n)
        assert (1+(n-1)*t/2)*(1+3*t)>1+F(1,n)
    print("Scalar root and endpoint comparisons for n=2 through n=40")

if __name__=="__main__":
    check_cost()
    check_retention()
    check_two()
