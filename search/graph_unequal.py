"""Exact finite checks for Graph dimension with unequal factors.

The proof of the asymptotic statements is analytic. These tests check
the finite recursions, coupling identities and boundary calculations.
Run python3 -B search/graph_unequal.py from the project directory.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import comb
from random import Random


def subsets(t):
    x = t
    while x:
        yield x
        x = (x - 1) & t
    yield 0


def score(y, table):
    z = 0
    for i, row in enumerate(table):
        z += ((y >> i) & 1) == row[z]
    return z


def forcing(mask, table):
    z = ans = 0
    for i, row in enumerate(table):
        if (mask >> i) & 1:
            ans |= row[z] << i
            z += 1
    return ans


def recursion(t, table):
    front = [0] * (len(table) + 1)
    for i, row in enumerate(table):
        bit = t >> i & 1
        front = [s + int(row[s] == bit and not (j and s == front[j-1] and bit))
                 for j, s in enumerate(front)]
    return front


def test_table(table):
    n = len(table)
    values = [score(t, table) for t in range(1 << n)]
    for mask in range(1 << n):
        wanted = forcing(mask, table)
        assert min(values[wanted | x] for x in subsets((1 << n)-1-mask)) >= mask.bit_count()
    for t in range(1 << n):
        opt = [n] * (n+1)
        for y in subsets(t):
            d = (t ^ y).bit_count()
            opt[d] = min(opt[d], values[y])
        for j in range(1, n+1):
            opt[j] = min(opt[j], opt[j-1])
        assert opt == recursion(t, table)
    return 1 << n


def predictor_tests():
    g = Random(3781)
    count = 0
    pairs = 0
    for n in range(1, 10):
        size = n * (n+1) // 2
        codes = range(1 << size) if n <= 4 else [g.getrandbits(size) for _ in range(75)]
        for code in codes:
            table = [[(code >> (i*(i+1)//2+s)) & 1 for s in range(i+1)]
                     for i in range(n)]
            pairs += test_table(table)
            count += 1
    print(count, "tables,", pairs, "patterns and as many deletion tests")


def path_value(coins, last, n, maximize):
    best = max if maximize else min
    v = [0] * (last+1)
    for i in range(n):
        for j in range(last+1):
            v[j] += coins[j*n + i]
            if j:
                v[j] = best(v[j], v[j-1])
    return v[-1]


def path_tests():
    cases = 0
    for n in range(1, 7):
        for k in range(5):
            if (k+1)*n > 14:
                continue
            paths = [tuple(j*n+i for i, j in enumerate(assignment))
                     for assignment in combinations_with_replacement(range(k+1), n)]
            for bits in product(range(2), repeat=(k+1)*n):
                costs = [sum(bits[i] for i in path) for path in paths]
                assert path_value(bits, k, n, True) == max(costs)
                assert path_value(bits, k, n, False) == min(costs)
                assert path_value([1-b for b in bits], k, n, True) == n - min(costs)
                cases += 1
    print(cases, "path comparisons with exhaustive weakly increasing paths")


def stationary_tests():
    count = 0
    for q in (Q(11, 20), Q(3, 5), Q(2, 3), Q(7, 9), Q(11, 12)):
        x = q-Q(1, 2)
        rho = (1-q)/q
        assert rho/(1-rho) == 1/(4*x) - Q(1, 2)
        assert rho/(1-rho)**2 <= 1/(16*x*x)
        for diff in range(-100, 2):
            orig, result = {}, {}
            for h in (0, 1):
                v = h-diff
                if v < 0:
                    continue
                prob = (q if h else 1-q) * (1-rho)*rho**v
                orig[(h, v)] = prob
                for bit in (0, 1):
                    h2 = max(bit, h-v)
                    v2 = h2 - (h-v)
                    result[h2, v2] = result.get((h2, v2), Q(0)) + prob/2
            assert orig == result
            count += 1
        for sign in (-1, 1):
            u = Q(1, 4)
            perturbed = x*(1+sign*u)
            n, k = 1, 4*x*x
            def objective(y):
                return n*y + k/(4*y)
            assert objective(perturbed)-objective(x) == n*x*u*u/(1+sign*u)
    print(count, "stationary differences plus moments and perturbation identities")


def prefix_tests():
    count = 0
    for p in (Q(0), Q(1, 32), Q(1, 16), Q(1, 7), Q(1, 2), Q(2, 3), Q(1)):
        for s in (1, 2, 4, 8, 16, 32, 64):
            law = [Q(1)]
            for i in range(2*s):
                new = [Q(0)] * (len(law)+1)
                for z, mass in enumerate(law):
                    hit = p if i < s or 4*z < s else 1-p
                    new[z] += (1-hit)*mass
                    new[z+1] += hit*mass
                law = new
            value = sum(i*m for i,m in enumerate(law))
            assert sum(law) == 1
            if p <= Q(1, 16):
                over = sum(comb(2*s,i)*p**i*(1-p)**(2*s-i)
                           for i in range(2*s+1) if 4*i >= s)
                assert value <= 2*p*s + 2*s*over
            if p <= Q(1, 2):
                assert value <= s
            else:
                low = sum(comb(s,i)*p**i*(1-p)**(s-i) for i in range(s+1) if 4*i < s)
                assert value <= s+s*low
            count += 1
    print(count, "prefix distributions and expectation bounds")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    predictor_tests()
    path_tests()
    stationary_tests()
    prefix_tests()
    print("All checks passed.")

