#!/usr/bin/env python3
"""Independent rational cross-check of the Gaussian separator in Q2.

No imports from the original certificate. Use the divergence theorem on
normal cones for the lower bounds. For the upper bound integrate directly
with power-series enclosures on a different partition. See the audit notes.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

UNIT = 10**14


def down(x):
    return Q((x*UNIT)//1, UNIT)


def up(x):
    return -down(-x)


def root(x, upper=False):
    """Enclose a square root on a fixed grid."""
    assert x >= 0
    a = isqrt(x.numerator*UNIT**2 // x.denominator)
    return Q(a+upper, UNIT)


def atan(x, upper=False):
    assert 0 <= x < Q(1,2)
    s = sum((-1)**i * x**(2*i+1)/(2*i+1) for i in range(20+upper))
    return up(s) if upper else down(s)


# pi/8 has tangent sqrt(2)-1.
PI = 8*atan(root(Q(2))-1)
PI_HI = 8*atan(root(Q(2),True)-1,True)
assert Q(31415926535,10**10) < PI < PI_HI < Q(31415926536,10**10)


def angle(dot, norm2):
    """Lower bound on arccos(dot / sqrt(norm2)), both arguments rational."""
    assert norm2 > dot*dot
    flip = dot < 0
    if flip:
        c = down(-dot/root(norm2,True))
    else:
        c = up(dot/root(norm2))
    assert 0 <= c < 1
    # tan(theta/4) = sqrt(1-c) / (sqrt(2) + sqrt(1+c)).
    t = root(1-c,flip) / (root(Q(2),not flip) + root(1+c,not flip))
    a = 4*atan(up(t) if flip else down(t),flip)
    return PI-a if flip else a


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mul(x,M,y):
    return dot(x,[dot(row,y) for row in M])


def eye(n):
    return [tuple(Q(i==j) for j in range(n)) for i in range(n)]


def solve(M,b):
    n = len(b)
    rows = [list(v)+[c] for v,c in zip(M,b)]
    for i in range(n):
        j = next((k for k in range(i,n) if rows[k][i]), None)
        if j is None:
            return None
        rows[i], rows[j] = rows[j],rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for k in range(n):
            if k != i:
                rows[k] = [x-rows[k][i]*y for x,y in zip(rows[k],rows[i])]
    return tuple(row[-1] for row in rows)


def mean(P):
    return tuple(sum(col)/len(P) for col in zip(*P))


def vertices(rows,weights,d):
    """Represent all signed coordinates as linear forms in d selected ones."""
    X = [tuple(Q(x) for x in row) for row in rows]
    p = tuple(Q(w,sum(weights)) for w in weights)
    C = list(zip(*X))
    cov = [[dot(p, [x*y for x,y in zip(a,b)])-dot(a,p)*dot(b,p)
            for a in C] for b in C]
    for I in combinations(range(len(C)),d):
        D = [[cov[i][j] for j in I] for i in I]
        B = [solve(D,tuple(row[j] for j in I)) for row in cov]
        if B[0] is not None:
            break
    assert all(B)
    assert cov == [[mul(a,D,b) for a in B] for b in B]
    V = B+[tuple(-z for z in v) for v in B]
    assert len(set(V)) == len(V)
    # D^{-1} is the Euclidean metric on the coordinates of the normal fan.
    inv = [solve(D,col) for col in eye(d)]
    assert all(dot(row,x)==Q(i==j) for i,row in enumerate(D)
               for j,x in enumerate(inv))
    return V,D,inv


def angular_bound(x,norm2,upper=False):
    return PI_HI-angle(-x,norm2) if upper else angle(x,norm2)


def triangle(u,v,w,H,upper=False):
    """Spherical excess, using tangent vectors at each vertex."""
    def inner(x,y,z):
        return mul(x,H,y)-mul(x,H,z)*mul(y,H,z)/mul(z,H,z)
    s = -PI if upper else -PI_HI
    for a,b,c in ((u,v,w),(v,w,u),(w,u,v)):
        s += angular_bound(inner(a,b,c),inner(a,a,c)*inner(b,b,c),upper)
    assert 0 < s < PI
    return s


def cone_bound(rows,weights,d,upper=False):
    pi = PI if upper else PI_HI
    V,D,H = vertices(rows,weights,d)
    # Polar vertices. All equalities are rational with the maximum scaled to 1.
    P = set()
    for B in combinations(V,d):
        a = solve(B,[Q(1)]*d)
        if a and max(dot(a,v) for v in V) <= 1:
            P.add(a)
    F = {v: {a for a in P if dot(a,v)==1} for v in V}
    for v in V:
        assert F[v]
        # Check that every signed column is exposed, preventing overcounting.
        z = mean(F[v])
        assert all(dot(z,w)<1 for w in V if w!=v)
    val = 0
    count = 0
    for v,w in combinations(V,2):
        section = F[v] & F[w]
        if len(section) < d-1:
            continue
        assert all(dot(mean(section),t)<1 for t in V if t not in (v,w))
        if d==3:
            assert len(section)==2
            a,b = section
            weight = angular_bound(mul(a,H,b),mul(a,H,a)*mul(b,H,b),upper)/(2*pi)
        else:
            assert d==4 and len(section)==4
            # The four boundary edges are the nontrivial extra equalities.
            E = {frozenset(section & F[t]) for t in V if t not in (v,w)
                 and len(section & F[t])>1}
            assert len(E)==4 and all(len(e)==2 for e in E)
            assert all(sum(a in e for e in E)==2 for a in section)
            area = sum(triangle(mean(section),a,b,H,upper) for a,b in E)
            weight = area/(4*pi)
        delta = [x-y for x,y in zip(v,w)]
        val += root(mul(delta,D,delta),upper)*weight
        count += 1
    return (up if upper else down)(val/root(2*pi,not upper)),count


def check_transfer():
    """Strict comparisons made by normal cones without differentiating a box."""
    tests, gains = 0, []
    for cells in ((1,1,1,0), (7,1,2,0), (4,2,1,3), (2,1,1,1,0), (1,3,2,3,1)):
        m = len(cells)-1
        p = [Q(x,sum(cells)) for x in cells]
        rows = eye(m)+[(0,)*m, (1,1)+(0,)*(m-2)]
        previous = None
        for frac in [Q(0), Q(1,8), Q(1,2), Q(1)]:
            u = frac*p[0]*p[1]
            w = [p[0]-u, p[1]-u, *p[2:m], p[-1]+u, u]
            assert min(w)>=0 and sum(w)==1
            assert [dot(col,w) for col in zip(*rows)] == p[:-1]
            rank = m-int(not w[-2])
            if rank==2:
                # The three coordinates sum to zero. The infinity norm
                # is therefore exactly half the sum of absolute values.
                var = [x*(1-x) for x in p[:-1]]
                lo = sum(root(x) for x in var)/root(2*PI_HI,True)
                hi = sum(root(x,True) for x in var)/root(2*PI)
            else:
                lo,count = cone_bound(rows,w,rank)
                hi,count2 = cone_bound(rows,w,rank,True)
                assert count==count2
            assert 0<lo<=hi<lo+Q(1,10**10)
            if previous is not None:
                assert lo>previous
                gains.append(lo-previous)
            previous = hi
            tests += 1
    print("Explicit pair transfers",tests,"Gaussian enclosures,",
          len(gains),"strict increases, least gain exceeds",
          int(min(gains)*10**7),"ten-millionths",flush=True)


def check_lower():
    # The four laws are transcribed from the paper.
    cases = [
        ("111 100 010 001",[1,1,1,1],3,661820),
        ("111 000 100 011 010 101",[1]*6,3,641878),
        ("1100 1010 0100 0010 0001",[7,7,5,5,8],3,643597),
        ("1000 0100 0010 0001 1100 0011",[3,3,3,3,4,4],4,646768)]
    for rows,p,d,lb in cases:
        v,count = cone_bound(rows.split(),p,d)
        assert v > Q(lb,10**6) > Q(16,25)
        print("Cone boundaries",count,"lower bound in millionths",int(10**6*v),flush=True)


# Alternative singleton bound. The tangent reference is F(2.3 z)^4.
S = 10**17
N = 1536
M = 768


def ceiling(x,d):
    return -((-x)//d)


def distribution():
    """Taylor bounds for integral_0^x exp(-y^2/2) dy, scaled by sqrt(2/pi)."""
    T = 10**54
    a = int(root(2/PI_HI)*UNIT)
    b = int(root(2/PI,True)*UNIT)
    lo,hi = [0],[0]
    for j in range(1,10*N+1):
        p = q = u = v = T
        for k in range(1,181):
            # p,q enclose T*(x^2/2)^k/k!.
            d = 2*N*N*k
            p = p*(j*j)//d
            q = ceiling(q*(j*j),d)
            if k%2:
                u -= ceiling(q,2*k+1)
                v -= p//(2*k+1)
            else:
                if k<180:
                    u += p//(2*k+1)
                v += ceiling(q,2*k+1)
        # Odd cutoff 179 for the lower bound and even 180 for the upper.
        lo.append((u*j*a*S)//(T*N*UNIT))
        hi.append(min(S,ceiling(v*j*b*S,T*N*UNIT)))
        assert 0<lo[j]<=hi[j]<=S and hi[j]>=hi[j-1]
    return lo,hi


def log_core(x):
    """Enclose -S log(x/S) using the usual series in 1-x/S."""
    assert S//2 <= x <= S
    a = b = S
    l = 0
    h = ceiling(S,65*2**64)
    for k in range(1,65):
        a = (a*(S-x))//S
        b = ceiling(b*(S-x),S)
        l += a//k
        h += ceiling(b,k)
    return l,h


LOG2 = log_core(S//2)


def logarithm(x):
    m = 0
    assert x>0
    while x<S//2:
        x *= 2
        m += 1
    a,b = log_core(x)
    return a+m*LOG2[0], b+m*LOG2[1]


def check_upper():
    lo,hi = distribution()
    # C = (10/23) integral (1-F^4(1+4L)). Bound both factors from below.
    small = Q(1,10**12)
    total = sum(lo[i]**4*(S+4*logarithm(hi[i])[0]) for i in range(1,8*N))
    C = Q(10,23)*(8-Q(total,N*S**5)+small)
    assert 0<C<Q(1,2)
    assert N%M == 0
    L = [logarithm(lo[i*(N//M)])[1] for i in range(1,8*M)]
    F = [ceiling(x**4,S**3) for x in hi]
    # The first parameter interval uses the analytic small-t estimate.
    R = Q(1,1000)
    T = 10000
    a = T//100
    panels = 0
    while a<T:
        b = min(T,a+max(1,a//160))
        # Upper CDF index at right endpoint and y=(i+1)/M.
        c = 23*b*T*N
        den = 10*(b*b+T*T)*M
        total = sum(F[ceiling(c*j,den)]*l for j,l in enumerate(L,2))
        high = Q(T,a)*(Q(total,M*S*S)+Q(61,M**4)+small)
        R = max(high,R)
        a = b
        panels += 1
    print("New tangent panels",panels,"upper bounds in millionths",
          *(ceiling(v.numerator*10**6,v.denominator) for v in (C,R,C+R)),flush=True)
    assert C+R < Q(16,25)


if __name__ == "__main__":
    check_lower()
    check_transfer()
    check_upper()
