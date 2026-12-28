#!/usr/bin/env python3
"""Exact checks for the two Question 3 papers. Run python3 -B search/agnostic_powers.py.

Only the short rational tables are needed for the mode proof. The other
computations check identities and examples in separate written arguments.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def counts(n, d):
    if d == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in counts(n - i, d - 1):
            yield (i,) + rest


def mode_regret(n, weights):
    """The multinomial expression given in the paper."""
    result = F(0)
    for v in counts(n, len(weights)):
        ways = factorial(n) // prod(map(factorial, v))
        mass = ways * prod(w**k for w, k in zip(weights, v))
        leaders = [w for w, k in zip(weights, v) if k == max(v)]
        result += mass * (max(weights) - F(sum(leaders), len(leaders)))
    return result / sum(weights)**(n + 1)


def ordered_regret(n, weights):
    """Independent recurrence on count vectors with the first draw recorded.

    We track the first position of a leader by conditioning on which tied
    leader was seen first. A tuple of first appearances is exact for all ties.
    """
    d = len(weights)
    states = {((0,) * d, ()): 1}
    for _ in range(n):
        nxt = defaultdict(int)
        for (v, order), ways in states.items():
            for j, w in enumerate(weights):
                u = v[:j] + (v[j] + 1,) + v[j+1:]
                new = order if v[j] else order + (j,)
                nxt[u, new] += ways * w
        states = nxt
    assert sum(states.values()) == sum(weights)**n
    loss = 0
    for (v, order), ways in states.items():
        j = max(order, key=lambda a: v[a])
        loss += (max(weights) - weights[j]) * ways
    return F(loss, sum(weights)**(n + 1))


def checked_regret(n, weights):
    val = mode_regret(n, weights)
    assert ordered_regret(n, weights) == val
    return val


def tables():
    print("Three names, thresholds and positive expansions")
    for n, p, h, expected, smallest in [
        (3, F(4, 11), F(13, 20), F(228, 625), F(258872, 10367643)),
        (4, F(5, 12), F(3, 4), F(1328, 3125), F(1999, 8748)),
        (5, F(5, 12), F(3, 4), F(245, 512), F(2567, 13122)),
    ]:
        weights = (3, 1, 1) if n < 5 else (2, 1, 1)
        assert n * checked_regret(n, weights) == expected > p
        coarse = n / (4 * sum(h**j for j in range(n)))
        assert h**(n+1) <= p and coarse < p
        assert coarse < F({3: 362, 4: 366, 5: 410}[n], 1000)
        d = n + 1
        f = [p*p, 0] + [4*p/n]*n
        f[2] -= 1
        f[-1] -= 2*p
        b = [sum(f[j]*comb(d-j, i-j)*h**(j-d) for j in range(i+1))
             for i in range(d+1)]
        assert min(b) == smallest > 0
        # Expand sum b_i t^i(h-t)^(d-i) back into the ordinary basis.
        assert [sum(b[i]*comb(d-i, j-i)*h**(d-j)*(-1)**(j-i)
                    for i in range(j+1)) for j in range(d+1)] == f
        print(n, "nJ", expected, "p", p, "h", h, "coarse", coarse, "min", min(b))
    print("Intervals for the three-symbol lower bound")
    start = 6
    for k, expected, floor in [(6, F(181, 2048), 530), (9, F(2381, 32768), 508),
                              (15, F(1707391, 33554432), 508)]:
        value = checked_regret(k, (2, 1, 1))
        assert value == expected
        assert start * value > F(floor, 1000) > F(1, 2)
        print(start, k, value, start * value)
        start = k + 1
    assert start == 16
    print("Binary endpoint comparisons")
    for n in range(4, 9):
        val = checked_regret(n, (2, 1))
        assert val > F(n**n, (n + 1)**(n + 1))
        print(n, val)
    def f(g):
        return g * (1-g)**2 * (2+g) / 4
    assert f(F(1, 4)) + F(1, 256) < f(F(1, 3))
    assert f(F(29, 100)) + F(14, 100)**2 / 16 < f(F(1, 3))
    assert F(29, 100)**2 > F(1, 12) and F(86, 100)**2 < F(3, 4)
    # A rational interval around the maximum at (sqrt(3)-1)/2.
    lo, hi = F(366, 1000), F(367, 1000)
    assert (2*lo + 1)**2 < 3 < (2*hi + 1)**2
    assert hi*(1-lo)**2*(2+hi)/4 < F(27, 256)


def path_prediction(i, j):
    """Types a, b, c, d, blank are numbered 0, 1, 2, 3, 4."""
    if i == 4:
        i, j = j, i
    if i == j or j == 4:
        return (int(i == 1), int(i == 3))
    if i//2 == j//2:
        return (i % 2, 1) if i < 2 else (1, i % 2)
    if {i, j} == {1, 3}:
        return (int(i == 1), int(i == 3))
    return (int(1 in (i, j)), int(3 in (i, j)))


def path_check(vector):
    a, b, c, d, t = vector
    B = b*(1+c+t) + 2*c*d
    D = d*(1+a+t) + 2*a*b
    outputs = [F(0), F(0)]
    for i, j in product(range(5), repeat=2):
        prob = vector[i]*vector[j]
        for k, prediction in enumerate(path_prediction(i, j)):
            outputs[k] += prediction * prob
    assert outputs == [B, D]
    u, s, v, w = b+d, a+c, b-d, a-c
    theta = v-w
    for i in (0, 1):
        K = (u-s)*(2*i - 4*u + u*u + u*(u-s))
        R = (b-a)*(i-B) + (c-d)*D
        assert 4*R == K + 2*i*theta - (1+u+3*t)*theta**2 - 4*t*theta*w + (s-u)*w*w
        if not i:
            bound = K+(s-u)*u*u+u*(1-2*u+t)**2/3
            assert bound == F(8, 3)*u*(1-2*u)*(2-u)-F(4, 3)*u*t*(4-2*u-t)
        elif not a:
            f = b*(1-b)**2+(1-3*b+3*b*b)*d-2*(1-b)*d*d
            assert R == f+d*(b-2*d)*t-d*t*t
    assert max(0, b-a, d-c) - (b-a)*B - (d-c)*D < F(173, 1000)


def quartic_check(x, y, z):
    s, t = x/2, z
    u = s+y
    K = y*(2-4*u+u*u+u*y)
    P = 32*((F(11, 16)-K)*(1+u+3*t) - (1+2*t*s)**2)
    assert P == (
        x**4-5*x**3*z+11*x*x*z*z+105*x*z**3+56*z**4
        -(46*x*x+105*x*z+76*z*z)*y*z+(47*x*x+115*x*z+76*z*z)*y*y
        +3*x**3*y+69*x*y**3+92*y**3*z+12*y**4
    )
    assert P >= 0


def critical_points():
    def f(b):
        return b*(1-b)**2 + (1-3*b+3*b*b)**2 / (8*(1-b))
    def slope(b):
        c = 1-b
        return (20*c-3*c*c-15+1/c**2)/8
    lo, hi = F(258, 1000), F(259, 1000)
    assert slope(lo) > 0 > slope(hi)
    assert F(11, 64) < f(F(1, 4)) == F(265, 1536)
    assert f(lo) + F(1, 10**6) < F(173, 1000)
    assert f(F(2, 5)) + F(1, 128) < F(11, 64)
    def square_derivative_numerator(g):
        return 5-14*g-31*g*g+16*g**3+24*g**4
    assert square_derivative_numerator(F(246, 1000)) > 0
    assert square_derivative_numerator(F(247, 1000)) < 0
    assert square_derivative_numerator(F(1, 4)) > -F(1, 10)
    assert F(3, 16) < F(63, 320) < F(63, 320)+F(1, 80*250) < F(1, 5)


def small_games():
    critical_points()
    # Full grids of orders 3 and 4 also test the polynomial identities at
    # every interpolation point for total degrees 3 and 4 on the simplex.
    total = 0
    for n in (3, 4, 8, 12):
        for v in counts(n, 5):
            path_check(tuple(F(i, n) for i in v))
            total += 1
        for v in counts(n, 3):
            quartic_check(*(F(i, n) for i in v))
    print("Checked the path rule, cubic identities and critical intervals on", total, "path laws")


def chains(r):
    result = [[0]]
    for i in range(r):
        out = []
        for chain in result:
            out.append(chain + [chain[-1] | (1 << i)])
            if len(chain) > 1:
                out.append([a | (1 << i) for a in chain[:-1]])
        result = out
    return result


def chain_tests():
    for r in range(1, 13):
        partition = chains(r)
        assert sorted(v for chain in partition for v in chain) == list(range(1 << r))
        assert len(partition) == comb(r, r//2)
        for chain in partition:
            assert chain[0].bit_count() + chain[-1].bit_count() == r
            for a, b in zip(chain, chain[1:]):
                assert (a | b) == b and (a ^ b).bit_count() == 1
    trials = 0
    for r, max_mass in ((2, 12), (3, 8), (4, 4)):
        w = comb(r, r//2)
        for total in range(1, max_mass+1):
            for masses in counts(total, (1 << r) - 1):
                p = (0,) + masses
                q = sum(p[a]*p[b] for a in range(1, len(p))
                        for b in range(1, len(p)) if (a & b) == a)
                assert w*q >= total*total
                trials += 1
    print("Symmetric chains checked to r=12 and", trials, "integer mass vectors tested")


if __name__ == "__main__":
    tables()
    small_games()
    chain_tests()
    print("All checks passed.")
