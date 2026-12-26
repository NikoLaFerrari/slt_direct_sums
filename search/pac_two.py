#!/usr/bin/env python3
"""Interval proof for the two-copy anchored binary PAC constant.

All computations affecting inequalities use integers on a fixed grid or
rational arithmetic. Run with python3 -B search/pac_two.py.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

DIGITS = 40
D = 10**DIGITS


class I:
    """Closed interval with endpoints given in multiples of 1/D."""
    __slots__ = ("l", "h")

    def __init__(self, lo, hi=None):
        self.l = lo
        self.h = lo if hi is None else hi
        assert type(lo) is int and type(self.h) is int and self.l <= self.h

    @staticmethod
    def exact(x):
        if isinstance(x, I):
            return x
        if type(x) is int:
            return I(D*x)
        assert not isinstance(x, float)
        q = Q(x)*D
        return I(q.numerator//q.denominator, -((-q.numerator)//q.denominator))

    def __add__(self, x):
        if isinstance(x, I):
            return I(self.l+x.l, self.h+x.h)
        if type(x) is int:
            return I(self.l+x*D, self.h+x*D)
        return NotImplemented

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return x + (-self)

    def __mul__(self, x):
        if type(x) is int:
            if x >= 0:
                return I(self.l*x, self.h*x)
            return I(self.h*x, self.l*x)
        if not isinstance(x, I):
            return NotImplemented
        vals = (self.l*x.l, self.l*x.h, self.h*x.l, self.h*x.h)
        return I(min(vals)//D, -((-max(vals))//D))

    __rmul__ = __mul__

    def __truediv__(self, x):
        if type(x) is int:
            assert x > 0
            return I(self.l//x, -((-self.h)//x))
        assert isinstance(x, I) and x.l > 0
        return self*I(D*D//x.h, -((-D*D)//x.l))

    def __pow__(self, n):
        assert type(n) is int and n >= 1
        return self if n == 1 else self*self**(n-1)

    def exp(self):
        return I(exp_point(self.l).l, exp_point(self.h).h)

    def mid(self):
        return Q(self.l+self.h, 2*D)

    def hull(self, other):
        return I(min(self.l, other.l), max(self.h, other.h))

    def __repr__(self):
        def show(n):
            whole, part = divmod(abs(n), D)
            prefix = "-" if n < 0 else ""
            return f"{prefix}{whole}.{part:0{DIGITS}d}"
        return f"[{show(self.l)}, {show(self.h)}]"


@lru_cache(maxsize=16384)
def exp_point(x):
    if x < 0:
        return I(D)/exp_point(-x)
    assert x <= 16*D
    # Positive Taylor terms through 40 at t=x/(32D) <= 1/2.
    # The tail is at most 2/41! < 1/D, before the five squarings.
    t = I(x)/32
    val = I(D)
    for k in range(40, 0, -1):
        val = 1+val*t/k
    val = I(val.l, val.h+1)
    for _ in range(5):
        val = val*val
    return val


class Dual:
    """An interval value and all its first derivatives."""
    __slots__ = ("v", "d")

    def __init__(self, value, derivatives):
        self.v, self.d = value, derivatives

    def __add__(self, other):
        if isinstance(other, Dual):
            return Dual(self.v+other.v, [a+b for a,b in zip(self.d,other.d)])
        return Dual(self.v+other, self.d)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.v, [-a for a in self.d])

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, other):
        if isinstance(other, Dual):
            return Dual(self.v*other.v, [a*other.v+self.v*b
                                        for a,b in zip(self.d, other.d)])
        return Dual(self.v*other, [a*other for a in self.d])

    __rmul__ = __mul__

    def __truediv__(self, k):
        assert type(k) is int and k > 0
        return Dual(self.v/k, [a/k for a in self.d])

    def exp(self):
        t = self.v.exp()
        return Dual(t, [t*a for a in self.d])


def equations(z):
    p,q,g,j,C,u,v,w,r,s,l,m,k,h = z

    def P(x, a):
        return x+a*x*x/2

    def B(x):
        return (1-g)*x+x*x/2+(1-j)*x*x*x/6

    def deriv(x):
        return (1-g)+x+(1-j)*x*x/2

    c0, c1, c2, c3, c4 = [C*t.exp() for t in (2*u, v+w, 2*r+s, l+m, k+h)]
    return [
        2*u*P(u,p)-c0, P(u,p)+u*(1+p*u)-c0,
        v*w.exp()+v*w*(q*v-p*w)/2-c1,
        w.exp()+w*(2*q*v-p*w)/2-c1,
        v*w.exp()+v*(q*v-2*p*w)/2-c1,
        2*r*(r.exp()-P(r,q))+2*s*B(r)-c2,
        r.exp()-P(r,q)+r*(r.exp()-1-q*r)+s*deriv(r)-c2,
        2*B(r)-c2,
        l+m*(l.exp()-B(l))-c3,
        1+m*(l.exp()-deriv(l))-c3, l.exp()-B(l)-c3,
        k+h*B(k)-c4, 1+h*deriv(k)-c4, B(k)-c4,
    ]


def jacobian(box):
    z = [Dual(x, [I(D*int(i == j)) for j in range(len(box))])
         for i,x in enumerate(box)]
    return [f.d for f in equations(z)]


def inverse(a):
    rows = [[x.mid() for x in row] + [Q(i == j) for j in range(len(a))]
            for i,row in enumerate(a)]
    for i, row in enumerate(rows):
        if not row[i]:
            j = next(j for j in range(i+1, len(a)) if rows[j][i])
            rows[i], rows[j] = rows[j], rows[i]
            row = rows[i]
        p = row[i]
        row[:] = [x/p for x in row]
        for j,r in enumerate(rows):
            if j != i:
                r[:] = [x-r[i]*y for x,y in zip(r,row)]
    return [[I.exact(x) for x in row[len(a):]] for row in rows]


def dot(a,b):
    assert len(a) == len(b)
    return sum(x*y for x,y in zip(a,b))


def root_box():
    start = ("0.82888978", "0.77266836", "0.22381278", "0.33498213",
             "0.39162332", "1.16257814", "1.10543119", "0.39030049",
             "0.60249163", "0.03017997", "0.61089160", "0.47156732",
             "1.21304674", "0.35308757")
    center = [I.exact(x) for x in start]
    for _ in range(3):
        inv = inverse(jacobian(center))
        f = equations(center)
        center = [I(round((x-dot(row,f)).mid()*D)) for x,row in zip(center,inv)]
    rad = 10**(DIGITS-20)
    box = [x+I(-rad,rad) for x in center]
    # Check that x -> x-R f(x) is a contraction from the box to itself.
    inv = inverse(jacobian(center))
    f = equations(center)
    cols = list(zip(*jacobian(box)))
    for i,row in enumerate(inv):
        v = dot(row,f)
        err = [int(i == j)-dot(row,col) for j,col in enumerate(cols)]
        norm = sum(max(abs(e.l),abs(e.h)) for e in err)
        assert norm*2 < D
        assert max(abs(v.l),abs(v.h))*2 < rad
    p,q,g,j,C,u,v,w,r,s,l,m,k,h = box
    assert all(x.l > 0 for x in box)
    assert all(x.h < D for x in (p,q,g,j,C,s,m,h))
    assert u.l > w.h and v.l > r.h and r.h < l.l and l.h < k.l
    assert C.l > I.exact("0.3916233242495588").h
    assert C.h < I.exact("0.3916233242495590").l
    ratio = C*exp_point(D)/2
    assert ratio.l > I.exact("0.5322712829541502").h
    assert ratio.h < I.exact("0.5322712829541503").l
    print("C", C, "ratio", ratio, flush=True)
    return box

def values(kind, x, y, root):
    """Unscaled numerator A+zB and its derivatives at fixed z."""
    p,q,g,j = root[:4]
    ex, ey = x.exp(), y.exp()
    half = I(D//2)

    def power(t):
        return (1-g)*t+t*t/2+(1-j)*t*t*t/6

    def prime(t):
        return (1-g)+t+(1-j)*t*t/2

    def second(t):
        return 1+(1-j)*t

    if kind == "00":
        A = x*y*(2+p*(x+y)/2)
        B = 1+x+y+(x*x+y*y)/4
        Ax, Ay = y*(2+p*(2*x+y)/2), x*(2+p*(x+2*y)/2)
        Bx, By = 1+x/2, 1+y/2
        Axx, Axy, Ayy = p*y, 2+p*(x+y), p*x
        Bxx, Byy = half, half
    elif kind == "10":
        A = x*ey+x*y*(q*x-p*y)/2
        B = ex-power(x)+ey-1-y-y*y/4
        Ax, Ay = ey+y*(2*q*x-p*y)/2, x*ey+x*(q*x-2*p*y)/2
        Bx, By = ex-prime(x), ey-1-y/2
        Axx, Axy, Ayy = q*y, ey+q*x-p*y, x*(ey-p)
        Bxx, Byy = ex-second(x), ey-half
    else:
        assert kind == "11"
        A = x*ey+y*ex-x*y*(2+q*(x+y)/2)
        B = power(x)+power(y)
        Ax = ey+y*ex-y*(2+q*(2*x+y)/2)
        Ay = ex+x*ey-x*(2+q*(x+2*y)/2)
        Bx, By = prime(x), prime(y)
        Axx, Axy, Ayy = y*(ex-q), ex+ey-2-q*(x+y), x*(ey-q)
        Bxx, Byy = second(x), second(y)
    return A,B,Ax,Ay,Bx,By,Axx,Axy,Ayy,Bxx,Byy


def convex(kind, x, y, z, root, free):
    # Positive definiteness of the Hessian of C exp(x+y+z)-A-zB
    # restricted to the given face. All three B functions have Bxy=0.
    A,B,Ax,Ay,Bx,By,Axx,Axy,Ayy,Bxx,Byy = values(kind,x,y,root)
    t = root[4]*(x+y+z).exp()
    hess = [[t-Axx-z*Bxx, t-Axy, t-Bx],
            [t-Axy, t-Ayy-z*Byy, t-By],
            [t-Bx, t-By, t]]
    i,j = free[:2]
    a,b,c = hess[i][i], hess[i][j], hess[j][j]
    if a.l <= 0 or (a*c-b*b).l <= 0:
        return False
    if len(free) == 2:
        return True
    assert free == [0,1,2]
    d,e,f = hess[0][2],hess[1][2],hess[2][2]
    return (a*c*f+2*b*d*e-a*e*e-c*d*d-f*b*b).l > 0


def in_peak(kind, x, y, z, root):
    p,q,g,j,C,u,v,w,r,s,l,m,k,h = root
    zero = I(0)
    peaks = {"00":[(u,u,zero)], "10":[(v,w,zero),(l,zero,m)],
             "11":[(r,r,s),(k,zero,h),(zero,k,h)]}
    for ref in peaks[kind]:
        # A coordinate free in the candidate domain cannot be discarded. A boundary
        # peak is used only when the candidate lies on that exact face.
        box = [x,y,z]
        free = [i for i in range(3) if ref[i].l > 0]
        if any(box[i].h != 0 for i in range(3) if i not in free):
            continue
        enlarged = [u.hull(v) for u,v in zip(box,ref)]
        if max(f.h-f.l for f in enlarged) > D//8:
            continue
        if convex(kind,*enlarged,root,free):
            return True
    return False


def split(x):
    m = (x.l+x.h)//2
    assert x.l < m < x.h
    return I(x.l,m), I(m,x.h)


def check(kind, root):
    C = root[4]
    domain = I(0,6*D)
    pending = [(domain,domain,0)]
    log = Counter()
    deepest = 0
    while pending:
        x,y,depth = pending.pop()
        deepest = max(deepest,depth)
        assert depth < 110, (kind,x,y)
        if kind != "10" and x.h < y.l:
            log["symmetry"] += 1
            continue
        A,B,Ax,Ay,Bx,By,*_ = values(kind,x,y,root)
        assert A.h >= 0 and B.h >= 0
        # Upper bound on max_{z>=0} exp(-z)(A+zB), monotone in A,B.
        if A.h >= B.h:
            upper = I(A.h)
        else:
            upper = I(B.h)*(I(A.h)/I(B.h)-1).exp()
        if upper.h < (C*(x+y).exp()).l:
            log["value"] += 1
            continue
        if A.l >= B.h:
            z = I(0)
        elif B.l <= 0:
            z = I(0,D)
        else:
            raw = 1-A/B
            z = I(max(0,raw.l),min(D,max(0,raw.h)))
        gx, gy = Ax-A+z*(Bx-B), Ay-A+z*(By-B)
        if gx.l > 0 or gy.l > 0 or (gx.h < 0 and x.l > 0) or (gy.h < 0 and y.l > 0):
            log["derivative"] += 1
            continue
        # The global maximum is strictly inside the artificial upper faces.
        if gx.h < 0 and x.h > 0:
            pending.append((I(0),y,depth+1))
            log["reduce"] += 1
            continue
        if gy.h < 0 and y.h > 0:
            pending.append((x,I(0),depth+1))
            log["reduce"] += 1
            continue
        if in_peak(kind,x,y,z,root):
            log["convex"] += 1
            continue
        if x.h-x.l >= y.h-y.l:
            pending.extend((a,y,depth+1) for a in split(x))
        else:
            pending.extend((x,b,depth+1) for b in split(y))
        log["split"] += 1
    assert log["split"]+1 == sum(log[k] for k in ("value","symmetry","derivative","convex"))
    print("Word",kind,dict(log),"maximum depth",deepest,flush=True)


def main():
    root = root_box()
    C = root[4]
    # A default other than 11 loses against a two-word prior with
    # one singleton of rate 7/10 and a joint example of rate 1/2.
    x,z = I.exact("0.7"),I.exact("0.5")
    assert ((x+z*(1+x.exp())/2)*(-x-z).exp()).l > C.h
    assert ((-I(D)).exp()+6*(-I(6*D)).exp()).h < C.l
    for kind in ("00","10","11"):
        check(kind,root)
    print("All two-copy interval checks passed.")


if __name__ == "__main__":
    main()
