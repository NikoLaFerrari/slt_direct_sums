#!/usr/bin/env python3
"""Exact finite checks for Identical uniform convergence curves and different product rates.

These exercises check formulas and ingredients. The existence of a single d
working for *every* sample size uses the asymptotic argument in the paper.
Run python3 -B search/uniform_counterexample.py with assertions enabled.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Enable assertions for this check")


def vectors(n, d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in vectors(n-i, d-1):
                yield (i,) + rest


def samples(n, d):
    for k in vectors(n, d):
        yield k, factorial(n) // prod(map(factorial, k))


def integer_score(k, weights, n):
    """Compute Q times phi and B, with Q=sum(weights).

    Six observations are (ordinary,0/1/2), (x_2,1), (z_1,2), blank.
    A comparison parameter can hit or miss the fourth observation.
    """
    Q = sum(weights)
    x = tuple(Q*c-n*a for c, a in zip(k, weights))
    # Enumerate the restricted C explicitly.
    values = [x[j] + take*x[3] + x[4] for j in range(3) for take in (0, 1)]
    pos, neg = max(values), -min(values)
    assert pos == max(x[:3]) + max(0, x[3]) + x[4]
    assert neg == -min(x[:3]) - min(0, x[3]) - x[4]
    return max(pos, neg), pos-neg


def weight(k, w):
    return prod(a**i for i, a in zip(k, w))


def derivative_of_weight(k, w):
    """Derivative of the numerator for probability Q^-n prod w_i^k_i.

    The parameter of differentiation is h in probabilities, with direction
    (1/3,1/3,1/3,0,0,-1). Return three times the derivative divided by Q.
    """
    result = 0
    for j, v in enumerate((1, 1, 1, 0, 0, -3)):
        if v and k[j]:
            result += v*k[j]*weight(k[:j] + (k[j]-1,) + k[j+1:], w)
    return result


def perturbation(w, n):
    """Compare direct polynomial differentiation to the n-1 identity."""
    Q = sum(w)
    direct = center = 0
    for k, ways in samples(n, 6):
        val, B = integer_score(k, w, n)
        sample_part = derivative_of_weight(k, w) * val
        signed_mass = weight(k, w) * (1 if B > 0 else -1)
        direct += ways*(sample_part-n*signed_mass)
        center += ways*signed_mass
    # direct has denominator 3 Q^n. Normalize the derivative by n below.
    shift = gain = bad = 0
    for k, ways in samples(n-1, 6):
        prob = ways * weight(k, w)
        val, B = integer_score(k, w, n)
        sigma = 1 if B > 0 else -1
        z = [Q*k[i] - n*w[i] for i in range(3)]
        g = -Q*sigma
        for j in range(3):
            y = k[:j] + (k[j]+1,) + k[j+1:]
            shift += prob*(integer_score(y, w, n)[0]-val)
            g += max(sigma*(a+Q*(j == i)) for i, a in enumerate(z)) - max(sigma*a for a in z)
        gain += prob*g
        bad += prob*(abs(B) <= 2*Q)
    assert direct == n*(shift-center)
    assert direct >= n*(gain-2*Q*bad)
    return F(direct, 3*n*Q**n)


def derivatives():
    num = ties = 0
    values = []
    for mass in (2, 4):
        for v in vectors(mass, 6):
            if not v[-1]:
                continue
            for n in range(2, 6):
                values.append(perturbation(v, n))
                num += 1
                ties += (v[0] == v[1] == v[2])
    for n in range(2, 10):
        for weights in [(4, 3, 5, 1, 2, 1), (0, 0, 1, 1, 1, 5), (1, 1, 1, 0, 0, 1)]:
            values.append(perturbation(weights, n))
            num += 1
    assert min(values) < 0 < max(values)
    print("Direct derivative identities and bounds", num, "including", ties, "balanced grid cases")
    print("Normalized derivative range in these tests", min(values), max(values))


def slot_checks():
    count = 0
    for z in product(range(-6, 7), repeat=3):
        q = 3
        a, b, c = sorted(z)
        assert a+c == sum(z)-b
        for s in (-1, 1):
            old = max(s*v for v in z)
            g = sum(max(s*(v+q*(i == j)) for i, v in enumerate(z))-old
                    for j in range(3)) - s*q
            if s > 0:
                assert g >= max(0, q-(c-b))
            else:
                assert g == max(0, q-(b-a))
        count += 1
    # Fractional means can be rounded, keeping a zero mean at zero.
    rounded = 0
    for q in range(1, 15):
        for a in product(range(q), repeat=3):
            choices = [(0,) if i == 0 else (0, q) for i in a]
            feasible = False
            for k in product(*choices):
                residual = [i-j for i, j in zip(k, a)]
                if 3*(max(residual)-min(residual)) <= 2*q:
                    feasible = True
                    break
            assert feasible
            rounded += 1
    print("Median and two sign gains", count, "triples, rounded means", rounded)


def sparse_checks():
    # Direct expectation for the two-symbol test law, including collisions.
    # An unoccupied slot chooses the unused third label.
    runs = 0
    for d in range(1, 36):
        for n in range(2, 21):
            score = 0
            # Single-slot marginal counts on the two equally likely symbols.
            for (a, b, rest), ways in samples(n, 3):
                score += ways*(2*d-2)**rest * (2*d*max(a,b)-n*(a+b > 0))
            value = F(d*score, (2*d)**(n+1))
            assert value >= n-F(3*n*n-n, 4*d)
            # The rational squared version of n(1-sqrt((3-1/n)/4)) > 1/3.
            assert (1-F(1, 3*n))**2 > (3-F(1, n))/4
            runs += 1
    print("Two-symbol benchmark checks", runs)


def shatters(rows, js):
    traces = {tuple(a[j] for j in js) for a in rows}
    for ref in traces:
        if len({tuple(x != y for x, y in zip(ref, row))
                for row in traces}) == 1 << len(js):
            return True
    return False


def graph_checks():
    # A finite truncation supplies examples. The countable proof is separate.
    for d in range(1, 5):
        c = [a + tuple(0 if i < k else 1 if i == k else 2 for i in range(3))
             + (2,)*3 for a in product(range(3), repeat=d) for k in range(4)]
        h = [(3,)*(d+3) + tuple(int(i == k) for i in range(3)) for k in range(4)]
        assert all(x != y for f in c for g in h for x, y in zip(f, g))
        assert shatters(c, range(d+1))
        # Test all groups of d+2 inputs by the necessary pair condition.
        for side in (c, h):
            forbidden = {pair for pair in combinations(range(d+6), 2)
                         if not shatters(side, pair)}
            for js in combinations(range(d+6), d+2):
                assert any(pair in forbidden for pair in combinations(js, 2))
    print("Finite graph examples and upper-bound pair condition for d=1,2,3,4")


if __name__ == "__main__":
    derivatives()
    slot_checks()
    sparse_checks()
    graph_checks()
    print("All checks passed.")
