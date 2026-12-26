#!/usr/bin/env python3
"""Checks for Fixed samples and symmetric inputs. Python 3 standard library.
The small-size conditional kernels and distribution changes use rationals.
The asymptotic comparisons use numerical values of the saddle and cumulants.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, log, prod
from functools import lru_cache
from collections import defaultdict


@lru_cache(None)
def kernel(r, m, sizes):
    """Inclusion-exclusion, one common denominator. Use m=0 for infinity."""
    k, *train = sizes
    u, v = (m-1, m) if m else (1, 1)
    n = len(train)
    term = den = v**k * prod(comb(r, s) for s in train)
    z = term
    for j in range(min(k, r-max(train))):
        x = -u*(k-j)*prod(r-s-j for s in train)
        y = (j+1)*v*(r-j)**n
        term, rem = divmod(term*x, y)
        assert not rem
        z += term
    return F(z, den)


def check_conditional():
    checked = 0
    for r, m, n in product(range(1, 5), (0, 2, 5), range(1, 4)):
        den = max(m, 1)**r
        a = F(1, m) if m else F(0)
        power = [int(den*a**j) for j in range(r+1)]
        total = defaultdict(int)
        for t in product(range(2**r), repeat=n+1):
            uncovered = t[0]
            for mask in t[1:]:
                uncovered &= ~mask
            total[tuple(x.bit_count() for x in t)] += power[uncovered.bit_count()]
        for sizes, num in total.items():
            val = F(num, den * prod(comb(r, k) for k in sizes))
            assert val == kernel(r, m, sizes)
            checked += 1
    print("Conditional kernels by direct enumeration", checked)
    count = 0
    for r, n, m in product(range(2, 9), (1, 2, 3), (0, 2, 3, 5)):
        for t in product(range(r+1), repeat=n+1):
            for j in range(2):
                if t[j] + 2 <= r:
                    s = list(t)
                    s[j] += 1
                    mid = kernel(r, m, tuple(s))
                    s[j] += 1
                    assert kernel(r, m, t) + kernel(r, m, tuple(s)) >= 2*mid
                    count += 1
    print("Rational second differences, test and one training row", count)
    kernel.cache_clear()


def check_change():
    """Enumerate column totals after tilting, including neighboring sizes."""
    count = 0
    for n, m in product((2, 3), (2, 3, 0)):
        b = 1-F(1, m) if m else 1
        for p in (F(1, 3), F(3, 7)):
            q = 1-p
            D = 1-b*q**n
            theta = p*D/(D-p*(1-D))
            t = theta*q/((1-theta)*p)
            R = {}
            for c in product(range(2), repeat=n+1):
                x = c[0]
                h = sum(c[1:])
                R[c] = (theta if x else 1-theta)*p**h*q**(n-h)
                if x:
                    R[c] *= (1-b if h == 0 else 1)/D
            assert sum(R.values()) == 1
            for i in range(n+1):
                assert sum(val*c[i] for c, val in R.items()) == theta
            dp = {(0,)*(n+1): F(1)}
            for r in range(1, 5):
                new = defaultdict(F)
                for c, u in R.items():
                    for old, weight in dp.items():
                        new[tuple(a+b for a, b in zip(c, old))] += weight*u
                dp = new
                for s in product(range(r+1), repeat=n+1):
                    norm = prod(comb(r, k) for k in s)
                    expect = (kernel(r, m, s)*norm * theta**s[0]
                              * (1-theta)**(r-s[0]) / D**s[0]
                              * p**sum(s[1:]) * q**(n*r-sum(s[1:])))
                    assert dp[s] == expect
                    if s[0] < r:
                        assert (theta/p)/((1-theta)/q) == t
                    count += 1
    print("Rational probabilities after tilting", count)
    kernel.cache_clear()


def saddle(n, m):
    b = 1-1/m if m else 1
    l, h = 0., 1.
    for _ in range(60):
        q = (l+h)/2
        if (1-b*q**n)**(1+1/n) > 1-b*q**(n-1):
            l = q
        else:
            h = q
    q = (l+h)/2
    p = 1-q
    D = 1-b*q**n
    rho = p*(1-D)/D
    theta = p/(1-rho)
    tau = -rho*theta/(1-theta)
    beta = (q+p/D**(1/n))**(-n)
    assert abs(log(beta) - theta*log(D)
               - n*(theta*log(theta/p)+(1-theta)*log((1-theta)/q))) < 1e-12
    h0 = 1+(n-1)*tau-n*rho**2
    C = ((1-tau)**(n-1)*h0)**(-0.5)
    # Derivatives in q and then in theta.
    dD = -n*b*q**(n-1)
    drho = 1-1/D-p*dD/D**2
    dtheta = (-1+theta*drho)/(1-rho)
    dtau = -drho*theta/(1-theta)-rho*dtheta/(1-theta)**2
    dlc = -0.5*(-(n-1)*dtau/(1-tau)
                + ((n-1)*dtau-2*n*rho*drho)/h0)/dtheta
    curvature = ((n+1)*dD/D + n*(n-1)*b*q**(n-2)/(1-b*q**(n-1)))/dtheta
    assert curvature > 0
    shift = -dlc / curvature
    return q, theta, beta, C, curvature, shift


def correction(n, m, q, theta):
    """Gaussian contractions of third and fourth cumulants."""
    b = 1-1/m if m else 1
    D = 1-b*q**n
    p = 1-q
    d = n+1
    z = {}
    for c in product((0, 1), repeat=d):
        h = sum(c[1:])
        u = (theta if c[0] else 1-theta)*p**h*q**(n-h)
        if c[0]:
            u *= (1-b if h == 0 else 1)/D
        z[tuple(a-theta for a in c)] = u
    a = [[sum(mass*x[i]*x[j] for x, mass in z.items()) for j in range(d)]
         + [float(i == j) for j in range(d)] for i in range(d)]
    for i in range(d):
        a[i] = [v/a[i][i] for v in a[i]]
        for j in range(d):
            if i != j:
                a[j] = [u-a[j][i]*v for u, v in zip(a[j], a[i])]
    az = {x: [sum(r[d+j]*x[j] for j in range(d)) for r in a] for x in z}
    def dot(x, y):
        return sum(u*v for u, v in zip(az[x], y))
    w = {x: dot(x, x) for x in z}
    assert abs(sum(z[x]*w[x] for x in z)-d) < 1e-10
    k4 = 3*sum(z[x]*w[x]**2 for x in z)-3*d*(d+2)
    k3 = 0.
    for x, y in product(z, repeat=2):
        t = dot(x, y)
        k3 += z[x]*z[y]*(9*w[x]*w[y]*t+6*t**3)
    return k4/24-k3/72-d*(1-1/(theta*(1-theta)))/12


def numerical():
    print("n m(0=inf)     q            theta        beta        C         phi''        shift        d")
    count = 0
    for n, m in product((2, 3, 4, 5), (2, 3, 0)):
        q, theta, beta, C, curv, shift = saddle(n, m)
        d = correction(n, m, q, theta)
        print(n, m, *(f"{v: .9f}" for v in (q, theta, beta, C, curv, shift, d)))
        if n == 2 and not m:
            assert abs(q**3+2*q*q-2) < 1e-12
        for r in (200, 400, 800):
            center = r*theta+shift
            k0 = round(center)
            predicted = (d - curv*shift**2/2 + curv*(k0-center)**2/2)
            v = min(kernel(r, m, (k,)*(n+1)) for k in range(k0-2, k0+3))
            observed = r*(log(float(v))-r*log(beta)-log(C))
            assert abs(predicted-observed)*r < 10, (r, predicted, observed)
            count += 1
    print("Checks of the expansion near the predicted center", count)
    print("n=2, m=infinity, r, k, ratio to C beta^r, observed correction, formula")
    n, m = 2, 0
    q, theta, beta, C, curv, shift = saddle(n, m)
    d = correction(n, m, q, theta)
    for r in (23, 50, 100, 200, 500, 1000, 2000):
        center = r*theta+shift
        k = round(center)
        score, s = min((kernel(r, m, (l,)*3), l) for l in range(k-2, k+3))
        pred = d + curv*((k-center)**2-shift**2)/2
        ratio = float(score)/(C*beta**r)
        print(r, s, *(f"{z:.9f}" for z in (ratio, r*log(ratio), pred)))


if __name__ == "__main__":
    check_conditional()
    check_change()
    numerical()
