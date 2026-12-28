#!/usr/bin/env python3
"""Certificates for The largest ambiguity in uniform convergence under powers.

All decisions use integers or fractions. The normal distribution function is
enclosed using trapezoidal sums and an explicit error. The cone integrals use
an upper bound on the error within each small cube, as proved in the paper.

Run python3 -B search/uniform_ambiguity.py without numerical libraries.
"""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import isqrt, lcm

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def ceildiv(x, y):
    return -(-x//y)

def pi_bounds():
    def atan(x):
        s = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(10))
        return s, s+x**21/21
    a, b = atan(Q(1,5))
    c, d = atan(Q(1,239))
    lo, hi = Q(314159265, 10**8), Q(314159266, 10**8)
    assert lo < 16*a-4*d <= 16*b-4*c < hi
    return lo, hi

S = 10**16
N = 4096
M = 512

def cdf_bounds():
    lo, hi = pi_bounds()
    L, U = 79788455, 79788457
    assert Q(L,10**8)**2 < 2/hi and Q(U,10**8)**2 > 2/lo
    P = 10**28
    t = 2*N*N
    ql = P*(t-1)//t
    qu = ceildiv(P*(2*t*(t-1)+1),2*t*t)
    rl,ru = ql*ql//P,ceildiv(qu*qu,P)
    gl = gu = P
    ol,ou = ql,qu
    area_lo = area_hi = 0
    fl,fu=[0],[0]
    for j in range(1,10*N+1):
        next_l,next_u=gl*ol//P,ceildiv(gu*ou,P)
        area_lo+=gl+next_l
        area_hi+=gu+next_u
        gl,gu=next_l,next_u
        ol,ou=ol*rl//P,ceildiv(ou*ru,P)
        # Trapezoidal error for g(x)=exp(-x^2/2), |g''|<=1.
        err=ceildiv(j*S,12*N**3)
        fl.append(S*area_lo*L//(10**8*2*N*P)-err)
        fu.append(min(S,ceildiv(S*area_hi*U,10**8*2*N*P)+err))
        assert 0<fl[-1]<=fu[-1]<=S
    return fl,fu

def logsmall(x):
    # Return enclosing multiples of 1/S for -log(x/S), S/2<=x<=S.
    assert S//2<=x<=S
    l=(S-x)*S//(S+x)
    h=ceildiv((S-x)*S,S+x)
    a=b=0
    u,v=l,h
    for j in range(1,28,2):
        a+=2*u//j
        b+=ceildiv(2*v,j)
        u,v=u*l*l//S**2,ceildiv(v*h*h,S**2)
    return a,b+ceildiv(3*S,29*3**29)

LOG2=logsmall(S//2)

def neglog(x):
    assert 0<x<=S
    m=0
    while 2*x<S:
        x*=2
        m+=1
    a,b=logsmall(x)
    return a+m*LOG2[0],b+m*LOG2[1]


def upper():
    fl,fu=cdf_bounds()
    assert N%M==0
    # The tangent point is the distribution function of the maximum
    # of four independent half normals with variance parameter 3/16.
    total=S
    for v in fl[1:8*N]:
        w=v**4//S**3
        if w==0:
            total+=S
        else:
            total+=S-w-w*neglog(w)[0]//S
    # sqrt(3)/4 <= .433013; 4/sqrt(3) <= 2.309402
    assert Q(433013,10**6)**2>Q(3,16)
    assert Q(2309402,10**6)**2>Q(16,3)
    const=Q(433013,10**6)*(Q(total,N*S)+Q(1,10**12))
    h=[v**4//S**3+1 for v in fu]
    logs=[neglog(fl[i*N//M])[1] for i in range(1,8*M)]
    step=10**6
    a=step//100
    best=Q(1,1000)
    count=0
    while a<step:
        z=min(step,a*201//200)
        # upper argument index for F(c(z) y)
        num=N*2309402*z*step
        den=M*10**6*(step**2+z**2)
        value=sum(h[ceildiv(num*j,den)]*w for j,w in enumerate(logs,2))
        inc=Q(step,a)*(Q(value,M*S*S)+Q(61,M**4)+Q(1,10**12))
        best=max(best,inc)
        a=z
        count+=1
    print("Sidak tangent grid",count,"constant <",ceildiv(const.numerator*10**7,const.denominator),
          "cell term <",ceildiv(best.numerator*10**7,best.denominator),"in 1e-7 units",flush=True)
    # Keep every margin in the printed certificate, including the split.
    assert count == 926
    assert const < Q(4282852,10**7) and best < Q(2080308,10**7)
    assert const+best<Q(16,25)


R=10**10

def root(x):
    return isqrt(R*R*x.numerator//x.denominator)

def factor(patterns):
    digits=[(tuple(map(int,v)),Q(w,sum(patterns.values()))) for v,w in patterns.items()]
    T=range(len(digits[0][0]))
    p=[sum(w*x[i] for x,w in digits) for i in T]
    C=[[sum((x[i]-p[i])*(x[j]-p[j])*w for x,w in digits) for j in T] for i in T]
    columns=[]
    for i in T:
        if C[i][i]:
            var=C[i][i]
            assert var>0
            col=C[i]
            columns.append([root(x*x/var)*(1 if x>=0 else -1) for x in col])
            C=[[C[a][b]-col[a]*col[b]/var for b in T] for a in T]
    assert all(not x for row in C for x in row)
    return list(zip(*columns))


def lower(patterns,M):
    L=factor(patterns)
    d=len(L[0])
    assert d in (3,4)
    T=range(d)
    m2=3*M*M
    grid=range(1-M,M,2)
    s=0
    # Cycle the row coordinates to put one dominant coordinate first.
    for k in T:
        U=[row[k:]+row[:k] for row in L]
        if d==3:
            for a,b in product(grid,repeat=2):
                v=max(abs(i*M+j*a+l*b) for i,j,l in U)
                q=m2+3*(a*a+b*b)+2
                s+=v*m2*m2//(M*q*q)
        else:
            for a,b,c in product(grid,repeat=3):
                v=max(abs(i*M+j*a+l*b+h*c) for i,j,l,h in U)
                q=m2+3*(a*a+b*b+c*c)+3
                sq=isqrt(R*R*m2//q)
                s+=v*m2*m2*sq//(M*q*q*R)
    C=Q(root(2/pi_bounds()[1]**3),R)*(1 if d==3 else Q(3,4))
    avg=Q(s,R*d*M**(d-1))-Q(d,R)-Q((d-1)*(d+1),2*M*M)
    val=C*d*2**(d-1)*avg
    print(tuple(patterns),d,M,"lower >=",val.numerator*10**6//val.denominator,"in 1e-6 units",flush=True)
    assert val>Q(16,25)
    return val


def patterns():
    return [
        ({"111":1,"100":1,"010":1,"001":1},96),
        ({"111":1,"000":1,"100":1,"011":1,"010":1,"101":1},128),
        ({"1100":7,"1010":7,"0100":5,"0010":5,"0001":8},128),
        ({"1000":3,"0100":3,"0010":3,"0001":3,"1100":4,"0011":4},80)
    ]


def oppair(n,threshold):
    # n singleton rows plus blank, singleton probabilities in decreasing order
    D=lcm(*range(1,n+1))
    pt=tuple([tuple([0]*n+[D])]+[tuple([D//j]*j+[0]*(n+1-j)) for j in range(1,n+1)])
    I=range(n+1); edges=list(combinations(I,2))
    triples=list(combinations_with_replacement(I,3))
    def certify(V,d):
        # 2*d^3 times each value conditioned on a triple of basis vertices
        bd=6*d**3*threshold.numerator//threshold.denominator
        m=[]
        for C in V:
            T=[[max(abs(((k==i)+(k==j))*d-2*C[k]) for k in range(n)) for i in I] for j in I]
            T1=[[sum(x*y for x,y in zip(A,row)) for row in T] for A in V]
            m.append([[sum(x*y for x,y in zip(B,row)) for row in T1] for B in V])
        for h,i,j in triples:
            if m[h][i][j]+m[i][j][h]+m[j][h][i]>bd:
                return False
        return True
    stack=[(pt,D,0)]
    depth=leaves=0
    while stack:
        V,d,k=stack.pop()
        assert k<60
        depth=max(depth,k)
        if certify(V,d):
            leaves+=1
            continue
        def dist(pair):
            return sum((x-y)**2 for x,y in zip(V[pair[0]],V[pair[1]]))
        a,b=max(edges,key=dist)
        center=tuple(x+y for x,y in zip(V[a],V[b]))
        twice=[tuple(2*x for x in v) for v in V]
        for j in (a,b):
            W=twice[:]
            W[j]=center
            stack.append((W,2*d,k+1))
    print("cells",n,"bound",threshold,"leaves",leaves,"max depth",depth)
    return leaves,depth


def two_laws():
    def value(rows,w):
        data=[(list(map(int,r)), Q(h,sum(w))) for r,h in zip(rows,w)]
        m=[sum(x[i]*u for x,u in data) for i in range(len(rows[0]))]
        return sum(u*v*max(abs(Q(a+b,2)-c) for a,b,c in zip(x,y,m))
                   for x,u in data for y,v in data)
    x=value(["00","01","10","11"],[1,2,1,2])
    if x!=Q(11,27):
        # The four weight positions can be chosen along any side.
        raise AssertionError(x)
    y=value(["100","010","001","110"],[27,27,30,16])
    assert y==Q(230727,500000)
    assert x>Q(2,5) and y>Q(23,50)
    print("Two-observation witnesses", x,y)


def verify_configurations():
    # The unbounded-size argument in the text reduces to these local tests.
    # A mask denotes the concepts accepting a labeled observation.
    def matchings(V):
        if not V:
            yield ()
        else:
            i=V[0]
            for a in matchings(V[1:]):
                yield (1<<i,)+a
            for j in V[1:]:
                for a in matchings([x for x in V if x not in (i,j)]):
                    yield ((1<<i)|(1<<j),)+a
    tested=0
    for m in (5,6,7,8):
        A=list(matchings(list(range(m))))
        for x,y in combinations(A,2):
            rows=set(x+y)
            pairs=[c for c in rows if c.bit_count()==2]
            if not any(j!=k and j&k for j,k in combinations(pairs,2)):
                continue
            ok=False
            for j,k in combinations(pairs,2):
                v=j&k
                if not v:
                    continue
                for c in range(m):
                    if (1<<c)&(j|k):
                        continue
                    s=j|k|(1<<c)
                    if {j,k,j^v,k^v,1<<c}<={r&s for r in rows}:
                        ok=True
                        break
                if ok:
                    break
            assert ok,(m,x,y)
            tested+=1
    print("Two-partition projections tested",tested)


if __name__=="__main__":
    two_laws()
    assert oppair(2,Q(2,5)) == (13,5)
    assert oppair(4,Q(23,50)) == (50,9)
    upper()
    values=[lower(weights,size) for weights,size in patterns()]
    bounds=[661820,641878,643597,646768]
    assert len(values)==len(bounds)
    assert all(v>=Q(b,10**6) for v,b in zip(values,bounds))
    verify_configurations()
    print("All checks passed.")
