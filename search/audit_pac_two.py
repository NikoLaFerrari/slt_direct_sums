#!/usr/bin/env python3
"""Independent enclosure for the deterministic-default two-bit PAC game.

This program imports no project code. It uses a finite prior with the
nonempty histories cut off at length 24, and a rational rule certified by
chords at the eight corners of each box. The candidate decimals were taken
from the older computation. No property of its solution is assumed.

Run with Python 3, assertions enabled. All inequalities are rational.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions for the proof checks")

# Throughout, x,y,z are the two singleton rates and the joint rate.
D = 10**52
LOW = Q("0.39162332424955888")
HIGH = Q("0.39162332424955890")
UP = int(HIGH*D)
assert Q(UP, D) == HIGH
assert 2*13**131*D < factorial(131)


@lru_cache(maxsize=32768)
def exp_bounds(x):
    """Integer bounds for D exp(x/D) by the Taylor series through term 130.

    The tail at 0 <= t <= 13 is at most 2*13**131/131!, less than 1/D.
    For the polynomial, the two Horner evaluations round down and up.
    """
    assert 0 <= x <= 13*D
    lo = hi = D
    for k in range(130, 0, -1):
        lo = D + (lo*x)//(k*D)
        hi = D - ((-hi*x)//(k*D))
    return lo, hi+1


def exp_pair(t):
    x = t*D
    assert x == int(x)
    a, b = exp_bounds(int(x))
    return Q(a, D), Q(b, D)


def lower_prior():
    """Lower bound for all rules, including nonsymmetric ones."""
    # Rename each singleton default zero. If the joint answer has a
    # zero, test that bit as one and take the other hidden bit uniform.
    x, z = Q(7, 10), Q(1, 2)
    assert (x + z*(1+exp_pair(x)[0])/2) > Q(43, 100)*exp_pair(x+z)[1]

    # Remaining defaults: 0, 0, 11. The prior has weights proportional to
    # rho * exp(x+y+z), so that the Poisson factors cancel in the loss.
    u, v, w, r, s, ell, m, k, h = (Q(t, 10**25) for t in (
        11625781411412025679955842, 11054311854756811494186608,
        3903004873874115536972880, 6024916288190171702431469,
        301799724627003598211366, 6108915979222872576965688,
        4715673212350917529393586, 12130467431238674390443000,
        3530875675794089593177457))
    a0, a2 = v*w*w/(2*u**3), v*v*w/(2*r**3)
    b = 2*s*r*a2
    c = b*(ell**2-r**2)/(k**2-ell**2)
    rows = []
    for weight, word, x, y, z in (
            (a0, (0, 0), u, u, 0),
            (1, (1, 0), v, w, 0),
            (a2, (1, 1), r, r, s),
            ((b+c)/(m*ell), (1, 0), ell, 0, m),
            (c/(h*k), (1, 1), k, 0, h)):
        assert weight > 0 and min(x, y, z) >= 0
        rows.append((weight, word, (x, y, z)))
        rows.append((weight, word[::-1], (y, x, z)))
    norm = sum(weight * exp_pair(sum(rates))[1] for weight, _, rates in rows)
    # Empty history has forced answers. Any observation of the pair or
    # both singletons identifies the word and contributes zero at best.
    risk = sum(weight * (rates[0]*word[0] + rates[1]*word[1]
                         + rates[2]*(word != (1, 1)))
               for weight, word, rates in rows)
    for known, bit, kind, i in product(range(2), range(2), range(2), range(1, 25)):
        # i repetitions of singleton known, labelled bit; test either
        # the other singleton (kind=0) or the pair (kind=1).
        amounts = [0, 0]
        for weight, word, rates in rows:
            if word[known] == bit:
                test_rate = rates[2 if kind else 1-known]
                amounts[word[1-known]] += weight*rates[known]**i*test_rate
        risk += min(amounts)/factorial(i)
    assert risk > LOW*norm
    print("Explicit prior, 10 terms with exchanges, counts 1..24 plus empty history", flush=True)


# A single rational rule for the upper bound. P[bit] is the chance of
# outputting 1 for the other singleton after two copies of 'bit'. It is
# one at count one and zero after count two. At a joint test the chances
# at counts 1,2,3,>=4 are (1,1/2,0,0) for known zero and (G,0,J,1)
# for known one. Known labels are always returned correctly.
P = (8288897756568401005929128*10**27, 7726683598598274370000215*10**27)
G = 2238127844454263140431837*10**27
J = 3349821286544481828739478*10**27
assert all(0 < prob < D for prob in (*P, G, J))

# Units L give integer coefficients for all polynomial terms below.
L = 12*D**4


@lru_cache(maxsize=16384)
def wrong(t, known, unseen):
    """Upper bound on L times the generating functions for wrong guesses.

    Histories are repetitions of the known singleton, intensity t/D.
    All sums start at count 1. The complement for the second output is
    formed before bounding the exponential so the rounding direction
    is correct for either unseen label.
    """
    total = (exp_bounds(t)[1]-D)*(L//D)
    one = t*(L//D) + 6*D*P[known]*t*t
    singleton = one if unseen == 0 else total-one
    if known == 0:
        one = t*(L//D) + 3*D**2*t*t
        pair = one if unseen == 0 else total-one
    else:
        zero = 12*D**2*(D-G)*t + 6*D**2*t*t + 2*(D-J)*t**3
        pair = zero if unseen == 1 else total-zero
    assert min(singleton, pair) >= 0
    return singleton, pair


@lru_cache(maxsize=65536)
def loss(a, b, x, y, z):
    """Upper bound on L*D times the joint risk with exp(-sum) removed."""
    singleton_b, joint_b = wrong(x, a, b)
    singleton_a, joint_a = wrong(y, b, a)
    return (L*(a*x + b*y + (1-a*b)*z)
            + y*singleton_b + x*singleton_a + z*(joint_b + joint_a))


def corners(a, b):
    # For x >= 6 or y >= 6, an unseen-bit union bound is enough.
    assert 6/exp_pair(6)[0] + 1/exp_pair(1)[0] < LOW
    # For fixed x,y the risk has form exp(-x-y-z)*(A+zB), A,B >= 0.
    # It decreases weakly for z >= 1. Check [0,6]^2 times [0,1].
    work = [(x*D, y*D, 0, D, 0) for x, y in product(range(6), repeat=2)]
    splits = passes = deepest = 0
    offsets = tuple(product(range(2), repeat=3))
    while work:
        x, y, z, w, depth = work.pop()
        deepest = max(depth, deepest)
        assert w > 0 and w % 2 == 0
        center = x+y+z+3*w//2
        # The numerator has nonnegative power-series coefficients, so
        # throughout the box it lies below the multilinear interpolation
        # of its values at the corners. The tangent at the central sum
        # is affine and lower bounds HIGH exp(x+y+z) throughout the box.
        slope = UP * exp_bounds(center)[0] * (L//(D*D))
        for i, j, k in offsets:
            delta = D+(i+j+k)*w-3*w//2
            if delta < 0 or loss(a, b, x+i*w, y+j*w, z+k*w) >= slope*delta:
                break
        else:
            passes += 1
            continue
        w //= 2
        assert depth < 48
        work.extend((x+i*w, y+j*w, z+k*w, w, depth+1) for i, j, k in offsets)
        splits += 1
    assert passes == 36+7*splits
    print(f"Word {a}{b}, splits {splits}, certified boxes {passes}, depth {deepest}", flush=True)


if __name__ == "__main__":
    lower_prior()
    for word in [(0, 0), (1, 0), (1, 1)]:  # 01 by coordinate exchange
        corners(*word)
    lo, hi = exp_pair(1)
    assert LOW*lo/2 > Q("0.5322712829541502")
    assert HIGH*hi/2 < Q("0.5322712829541503")
    print("0.5322712829541502 < b2 < 0.5322712829541503")
