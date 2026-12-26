#!/usr/bin/env python3
"""Interval checks for Gaussian pair tests in direct sums, COLT Question 2.
Python 3 without dependencies. No floating-point arithmetic enters the checks.
The Gaussian comparison, limit and concentration arguments are in the paper.
"""
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

DIGITS = 50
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

    def sqrt(self):
        assert self.l >= 0
        return I(isqrt(D*self.l), isqrt(D*self.h)+1)

    def exp(self):
        return I(exp_at(self.l).l, exp_at(self.h).h)

    def log(self):
        return I(log_at(self.l).l, log_at(self.h).h)

    def below(self, y):
        return self.h < I.exact(y).l

    def above(self, y):
        return self.l > I.exact(y).h

    def __repr__(self):
        def fmt(i):
            return ("-" if i < 0 else "")+str(abs(i)//D)+"."+str(abs(i) % D).zfill(DIGITS)
        return "["+fmt(self.l)+", "+fmt(self.h)+"]"


u = I.exact
one = u(1)
zero = u(0)


def atan_inv(n):
    def series(stop):
        return sum((Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(stop)), Q())
    return I(u(series(50)).l, u(series(51)).h)


PI = 16*atan_inv(5)-4*atan_inv(239)
C = one/(2*PI).sqrt()


@lru_cache(maxsize=16384)
def exp_at(x):
    # Evaluate exp(|x|/1024) before ten squarings. Beyond the 28th
    # positive term the whole remainder is smaller than the last term.
    assert abs(x) <= 102*D
    v = abs(x)
    lo = hi = alo = ahi = D
    for j in range(1, 29):
        f = 1024*D*j
        lo = lo*v//f
        hi = (hi*v+f-1)//f
        alo += lo
        ahi += hi
    ahi += hi
    for _ in range(10):
        alo = alo*alo//D
        ahi = (ahi*ahi+D-1)//D
    if x < 0:
        return I(D*D//ahi, (D*D+alo-1)//alo)
    return I(alo, ahi)


def small_log(z):
    # Argument in [1,2], up to roundoff. log z = 2 atanh((z-1)/(z+1)).
    x = (z-1)/(z+1)
    assert x.l >= 0 and x.h*2 <= D
    y = x*x
    v = x
    ans = zero
    for j in range(54):
        ans += v/(2*j+1)
        v *= y
    return 2*ans+I(0, 4*v.h)


LOG2 = small_log(u(2))


def log_at(x):
    assert x >= D
    k = max(0, x.bit_length()-D.bit_length())
    if D*2**k > x:
        k -= 1
    assert D*2**k <= x < D*2**(k+1)
    return small_log(I(x)/2**k)+k*LOG2


def phi(x):
    return C*(-x*x/2).exp()


@lru_cache(maxsize=8192)
def Phi_at(a):
    if a < 0:
        return 1-Phi_at(-a)
    if a >= 8*D:
        # Q(8) <= phi(8)/8 < 10^-15.
        return I(D-D//10**15, D)
    # Phi(x)-1/2 = phi(x) (x + x^3/3 + x^5/15 + ...).
    # All terms are nonnegative. At tail ratio <=1/2 use twice the next term.
    xs = a*a
    ll = hh = total_l = total_h = a
    j = 0
    while True:
        j += 1
        den = D*D*(2*j+1)
        ll = ll*xs//den
        hh = (hh*xs+den-1)//den
        if den >= 2*xs and hh <= 10**12:
            total_h += 2*hh
            break
        total_l += ll
        total_h += hh
    return one/2+phi(I(a))*I(total_l, total_h)


def Phi(x):
    return I(Phi_at(x.l).l, Phi_at(x.h).h)


def gaussian_checks():
    assert PI.above("3.14159265358979323846264338327950") and PI.below("3.14159265358979323846264338327951")
    assert (phi(u(8))/8).below(Q(1, 10**15))
    assert C.below(".399")
    assert C.above(".39894")
    assert LOG2.above(".69314718055994530941") and LOG2.below(".69314718055994530942")
    print("Machin, geometric tails, square roots, normal scale: passed.")


def homogeneous(d, x):
    return (d*Phi(x)**(d-1)).sqrt()*phi(x) if d > 1 else phi(x)


def degree_bounds():
    # log derivative has the sign of (d-1)*phi(x)-2x Phi(x).
    def derivative(d, x):
        return (d-1)*phi(x)-2*x*Phi(x)

    for d in range(2, 10):
        low, high = 0, 2*D
        for _ in range(48):
            x = (low+high)//2
            val = derivative(d, I(x))
            if val.l > 0:
                low = x
            elif val.h < 0:
                high = x
            else:
                raise ArithmeticError("Refine intervals at stationary point")
        assert derivative(d, I(low)).l > 0 and derivative(d, I(high)).h < 0
        bound = homogeneous(d, I(low, high))
        assert bound.below(".424" if d == 2 else ".42167")
        print("degree", d, "peak upper bound x 10^9, rounded up", (bound.h*10**9+D-1)//D)
    assert homogeneous(3, u('.5')).above('.4216')
    assert derivative(9, u(1)).l > 0
    left, right = u(".205"), u(".43")
    assert Phi(left).above(".58") and Phi(right).below(Q(2, 3))
    assert derivative(2, left).l > 0 and derivative(2, right).h < 0
    assert homogeneous(2, left).below(".42167") and homogeneous(2, right).below(".42167")


def collision_bound():
    # Uniform two-configuration margin over a=Phi(b) in [.58, 2/3].
    assert Phi(u(".19")).below(".58") and Phi(u(".44")).above(Q(2, 3))
    ub = 0
    for i in range(1900, 4400):
        b = I(i*(D//10000), (i+1)*(D//10000))
        a = Phi(b)
        r = (1-a)/a
        assert r.h*4 < 3*D
        delta = a*a-(1-a)+phi(b)**2*r
        assert delta.l > 0
        v = (2*a).sqrt()*phi(b)-delta**2/(4*C)
        ub = max(ub, v.h)
    assert I(ub).below(".42118")
    print("Two-configuration bound over 2500 intervals", I(ub))


# Positive integer weights for the 256 revelations. Only these integers
# and the rational threshold enter the certificate.
WEIGHTS = (
    64357077650, 17087569755, 6288612614, 2960273372, 1642623280, 1020783298, 688201583, 493163895,
    370495582, 289009888, 232464140, 191803202, 161689632, 138827945, 121102106, 107107193,
    95883051, 86756747, 79246025, 72998297, 67751154, 63306147, 59511003, 56247273,
    53421590, 50959563, 48801501, 46899214, 45213555, 43712727, 42370873, 41166627,
    40081924, 39101121, 38210310, 37397062, 36650629, 35962091, 35324386, 34732119,
    34180958, 33666881, 33185686, 32732885, 32304085, 31895552, 31504622, 31129733,
    30770077, 30424959, 30093283, 29773378, 29463229, 29160952, 28865239, 28575538,
    28291924, 28014692, 27743905, 27479110, 27219338, 26963382, 26710198, 26459239,
    26210557, 25964652, 25722099, 25483170, 25247603, 25014644, 24783345, 24552963,
    24323277, 24094665, 23867876, 23643618, 23422148, 23203090, 22985589, 22768729,
    22551993, 22335541, 22120125, 21906664, 21695715, 21487113, 21280020, 21073355,
    20866389, 20659153, 20452420, 20247230, 20044236, 19843258, 19643324, 19443212,
    19242163, 19040331, 18838680, 18638345, 18439864, 18242776, 18045861, 17847896,
    17648441, 17448135, 17248280, 17049963, 16853307, 16657386, 16460881, 16263040,
    16064284, 15866015, 15669729, 15476056, 15284428, 15093637, 14902884, 14712574,
    14524225, 14339555, 14159386, 13983196, 13809675, 13637862, 13467979, 13301297,
    13139080, 12981432, 12826921, 12673326, 12518906, 12363182, 12206588, 12049309,
    11890307, 11727469, 11558890, 11384374, 11206012, 11027410, 10852263, 10683396,
    10522753, 10371570, 10229423, 10092841, 9952617, 9773380, 9618698, 9468040,
    9317548, 9167083, 9017261, 8868305, 8720257, 8573134, 8426949, 8281717,
    8137449, 7994161, 7851864, 7710573, 7570301, 7431060, 7292863, 7155722,
    7019649, 6884656, 6750754, 6617954, 6486267, 6355701, 6226266, 6097971,
    5970824, 5844833, 5720004, 5596344, 5473859, 5352554, 5232433, 5113500,
    4995759, 4879213, 4763863, 4649711, 4536759, 4425006, 4314454, 4205102,
    4096948, 3989993, 3884234, 3779671, 3676301, 3574123, 3473134, 3373333,
    3274718, 3177288, 3081040, 2985974, 2892089, 2799386, 2707864, 2617525,
    2528372, 2440407, 2353635, 2268061, 2183692, 2100536, 2018602, 1937903,
    1858450, 1780259, 1703345, 1627728, 1553426, 1480462, 1408859, 1338643,
    1269840, 1202478, 1136588, 1072200, 1009345, 948054, 888361, 830297,
    773894, 719183, 666192, 614950, 565483, 517814, 471964, 427952,
    385793, 345500, 307086, 270560, 235935, 203224, 172450, 143648,
    116876, 92227, 69851, 49977, 32928, 19115, 8931, 2560,
)

def valid_lower():
    # Q(b, rho) = Phi(b)^2 + (1/pi)*integral_{sqrt(1-rho)}^1 h(y)dy.
    # Convex h gives lower bounds by midpoint sums. Use dyadic refinement
    # on the initial, largest intervals and one midpoint near the end.
    assert sum(WEIGHTS) == 10**11 and min(WEIGHTS) > 0 and len(WEIGHTS) == 256
    b = u(".3144")
    assert (4*b*b).below(1)
    first, prev = one, one
    ans = zero
    total = sum(WEIGHTS)
    parts = 0
    for i, t in enumerate(WEIGHTS):
        if i == 0:
            dq = Phi(b)**2
        else:
            lo, hi = first, prev
            n = 512 if i < 10 else 16
            step = (hi-lo)/n
            result = zero
            for j in range(n):
                y = lo+(2*j+1)*step/2
                den = 2-y*y
                result += (-(b*b)/den).exp()/den.sqrt()
            dq = step*result/PI
            parts += n
        ans += (u(Q(t, 10**11))*dq).sqrt()
        total -= t
        prev, first = first, u(Q(total, 10**11)).sqrt()
    lower = u(2).sqrt()*phi(b)*ans
    print("Pair test lower bound, midpoint panels", parts, lower)
    assert lower.above(".42178497")


def upper_integrand(x, m, d, s):
    # psi(x) >=0. Clamp the lower exponential moment to 1 before logging.
    a = Phi(-x/s)
    b = Phi(x/s+s*m)
    v = a+(m*(x+d*m)).exp()*b
    return I(max(D, v.l), max(D, v.h)).log()/m


def one_step_upper():
    # Integrate each heat convolution by midpoint quadrature on [-10,10].
    # Analytic margins and the bound on the second derivative in the shell
    # density appear in the proof. Only integers enter this calculation.
    m, d, lam = u("8.33"), u(".0317"), u(".081")
    s = (2*d).sqrt()
    chain = []
    for i in range(-10000, 10000):
        x = (2*i+1)*one/2000
        psi = upper_integrand(x, m, d, s)
        assert psi.l >= 0 and psi.h < abs(x.l)+D
        chain.append(((x-lam)**2, psi))
    peak = 0
    for i in range(580, 669, 4):
        a = i*one/1000
        q = a-d
        assert (2*q).above(1) and (2*q).below("1.28")
        assert (C/((2*q)**3).sqrt()).below(".4")
        acc = zero
        for z, psi in chain:
            acc += psi*(-z/(4*q)).exp()
        v = (acc/1000)*(C/(2*q).sqrt())-lam*a-m*d*(a-d/2)
        peak = max(peak, v.h)
    # Omitted tails < 10^-10. Quadrature error <= 10^-6. Linear
    # interpolation on the mesh of width 0.004 costs <= 0.8*10^-6.
    ub = I(peak)+u(".0000000001")+u(".000001")+u(".0000008")
    print("One-step upper bound with all margins over 23 grid points", ub)
    assert ub.below(".42193790")


if __name__ == "__main__":
    gaussian_checks()
    degree_bounds()
    collision_bound()
    valid_lower()
    one_step_upper()
    print("All stated rational bounds passed.")
