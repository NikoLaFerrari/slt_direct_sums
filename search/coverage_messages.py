#!/usr/bin/env python3
"""Exact finite checks for Posterior couplings in the coverage problem.

Run python3 -B search/coverage_messages.py from the project root.
The logarithm bounds and three-task marginals are shared with coverage_blocks.py.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod

from coverage_blocks import S, mu, check_cost, log_bounds


def three(a, b, d):
    assert a + 3*b + d == 1000
    return (a, b, b, b, d)


def messages(x, y, union):
    for w in range(8):
        if union:
            if x & ~w == 0 and w & ~(x|y) == 0:
                yield w
        elif w & ~x == 0 and x & ~(y|w) == 0:
            yield w


def check_tables(union, eta, u, count, bound, needed):
    rows = []
    scale = 10**8
    for x, weight in zip(S, u):
        row = []
        for image in product(*(messages(x, y, union) for y in S)):
            R = [0]*8
            for w, e in zip(image, eta):
                R[w] += e
            assert sum(R) == 1000
            # Integer overestimate of scale * weight * sqrt(R[w]).
            row.append([weight*(isqrt(t*scale**2) + int(t > 0)) for t in R])
        rows.append(row)
    assert prod(map(len, rows)) == count
    upper = F(max(sum(sum(col)**2 for col in zip(*table)) for table in product(*rows)),
              scale**2 * 1000**3)
    assert upper < bound
    penalty = sum(mu[x]*log_bounds(mu[x]**3 * 1000**3 / (a*a*b))[1]
                  for x, a, b in zip(S, u, eta))
    lower = -log_bounds(bound)[1] - penalty
    assert lower > needed
    print("Union" if union else "Residual", count, "tables, A at most", upper)
    print("Cost strictly exceeds", needed)


def coefficients():
    # q^3 + 2 q^2 - 2 increases on (0,1).
    q0, q1 = F(83928675521416, 10**14), F(83928675521417, 10**14)
    assert q0**3 + 2*q0**2 < 2 < q1**3 + 2*q1**2
    p0, p1 = 1-q1, 1-q0
    r0, r1 = q0**2/(1+q1), q1**2/(1+q0)
    t0, t1 = p0/(1-r0), p1/(1-r1)
    assert 0 < t0 < t1 < F(1,2)
    d0, d1 = t0/(1-t0), t1/(1-t1)
    k0, k1 = 1-p1*q1/t0, 1-p0*q0/t1
    j0, j1 = 1-p1*q1/(1-t1), 1-p0*q0/(1-t0)
    assert 0 < r0 < r1 < k0 < k1 < j0 < j1 < 1

    def residual(r, d, k):
        return r**10 * (1+(1+d**10/2)**2) - k**10/4

    def union(r, d, j):
        return r**10 * (d**10 + F(9,4)) - j**10/4

    def report(name, lo, hi, scale):
        a, b = lo*scale//1, hi*scale//1+1
        assert a < b < 0
        print(name, "coefficient times", scale, "lies between", a, "and", b)

    report("Residual", residual(r0, d0, k1), residual(r1, d1, k0), 10**9)
    report("Union", union(r0, d0, j1), union(r1, d1, j0), 10**9)
    # The union coefficient is already negative at order three.
    assert - (r0*d0)**3 + F(9,4)*r1**3 - j0**3/4 < 0


if __name__ == "__main__":
    check_cost()
    check_tables(False, three(473, 164, 35), three(241, 195, 174),
                 4096, F(40630, 100000), F(7639, 10000))
    check_tables(True, three(419, 183, 32), three(262, 194, 156),
                 262144, F(41253, 100000), F(7840, 10000))
    coefficients()

