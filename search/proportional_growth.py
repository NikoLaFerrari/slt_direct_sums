"""Exact finite checks for When tasks and sample size grow together.

All comparisons involving counts are conditional on a fixed total sample size.
The Poisson mean in centered scores is kept separate from that size.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, prod
from fractions import Fraction as F

# A binary hypothesis is (0, bit). Records use integer code 2*x + y.
LAWS = [
    ((4, 0, 1, 0), (1, 0, 0, 4)),
    ((2, 0, 3, 0), (3, 0, 0, 2)),
    ((3, 0, 1, 1), (1, 0, 2, 2)),
    ((2, 1, 2, 0), (1, 0, 1, 3), (0, 1, 1, 3)),
    ((1, 2, 1, 1), (3, 1, 1, 0)),
]
assert all(sum(law) == 5 for prior in LAWS for law in prior)


def bayes_success(atoms, n):
    """Prior is uniform on integer laws on records (observation, x, y)."""
    mass = sum(a[-1] for a in atoms[0])
    scores = defaultdict(lambda: defaultdict(int))
    for law in atoms:
        assert sum(a[-1] for a in law) == mass
        for seq in product(law, repeat=n + 1):
            history = tuple(row[0] for row in seq[:-1])
            _, x, y, _ = seq[-1]
            scores[history, x][y] += prod(row[-1] for row in seq)
    return F(sum(max(v.values()) for v in scores.values()),
             len(atoms) * mass ** (n+1))


@lru_cache(None)
def one_prior(i, n):
    return bayes_success([[(z, z//2, z%2, w)
                           for z, w in enumerate(law) if w]
                          for law in LAWS[i]], n)


def block_atoms(a, b, weight, reveal):
    laws = []
    for left, right in product(LAWS[a], LAWS[b]):
        law = []
        for j, p, weights in ((0, weight, left), (1, 4-weight, right)):
            for z, u in enumerate(weights):
                if not u:
                    continue
                pair = (0, z) if j else (z, 0)
                x = tuple(t//2 for t in pair)
                y = tuple(t%2 for t in pair)
                if reveal:
                    x = (j, x)
                law.append(((x, y), x, y, p*u))
        laws.append(law)
    return laws


def check_bayes():
    tests = strict = 0
    for a, b in product(range(len(LAWS)), repeat=2):
        for weight, n in product(range(1, 4), range(4)):
            p = F(weight, 4)
            expected = sum(comb(n,k) * p**k * (1-p)**(n-k)
                           * (p*one_prior(a,k)+(1-p)*one_prior(b,n-k))
                           for k in range(n+1))
            hidden, shown = [bayes_success(block_atoms(a,b,weight,w), n)
                             for w in (False, True)]
            assert hidden <= shown == expected
            tests += 1
            strict += hidden < shown
    print("Bayes comparisons", tests, "strict gain on revealing indices", strict)


def ok(bit, z):
    return int((bit if z//2 else 0) == z%2)


def check_centering():
    tests = 0
    means = [(1, 3), (2, 1)]
    for a, b in product((LAWS[0][0],LAWS[3][0]),(LAWS[1][1],LAWS[3][2])):
        for left, right in means:
            obs = [(i,z) for i in range(2) for z in range(4) if (a,b)[i][z]]
            for n in range(4):
                for seq in product(obs,repeat=n):
                    subscores = []
                    for j,rate,law in [(0,left,a),(1,right,b)]:
                        subscores.append([5*sum(ok(h,z) for i,z in seq if i==j)
                                          - rate*sum(w*ok(h,z) for z,w in enumerate(law))
                                          for h in range(2)])
                    scores = []
                    for h in product(range(2),repeat=2):
                        joint = lambda i,z: ok(h[0],z if i==0 else 0)*ok(h[1],z if i else 0)
                        count = sum(joint(i,z) for i,z in seq)
                        pop = sum((left,right)[i]*(a,b)[i][z]*joint(i,z) for i,z in obs)
                        scores.append(5*count-pop)
                        assert 5*count-pop == sum(subscores[j][h[j]] for j in (0,1))
                    for sign in (-1,1):
                        assert max(sign*u for u in scores) == sum(
                            max(sign*v for v in row) for row in subscores)
                        tests += 1
    print("Signed process comparisons", tests)


def check_translation():
    # Two candidates at three inputs. Some test labels are impossible.
    columns = ((2,2),(0,1),(2,0))
    tests = 0
    for r in range(1,4):
        for x in product(range(3),repeat=r):
            common = all(columns[j][0]==columns[j][1] for j in x)
            for y in product(range(3), repeat=r):
                bad = any(b not in columns[j] for j,b in zip(x,y))
                for h in product(range(2),repeat=r):
                    original = int(y==tuple(columns[j][v] for j,v in zip(x,h)))
                    score = int(all(columns[j][0]==columns[j][1] or columns[j][v]==b
                                    for j,b,v in zip(x,y,h))) if not bad else 0
                    assert original == score
                    assert original+bad == (1 if bad else score)
                    for pred in product(range(2),repeat=r):
                        mapped = tuple(columns[j][v] for j,v in zip(x,pred))
                        want = (0,)*r if bad else tuple(
                            int(columns[j][0]!=b) for j,b in zip(x,y))
                        assert int(pred==want) <= int(mapped==y) + int(bad)
                        if common and not bad:
                            assert y==mapped
                        tests += 1
    print("Record and prediction translations", tests)


def check_orders():
    # Order rounding bound, using exact masses of ternary sequences.
    tests = 0
    for a in range(6):
        for b in range(6-a):
            weights = (a,b,5-a-b)
            p = F(max(weights),5)
            unequal = 1 - sum(F(x,5)**2 for x in weights)
            for n in range(1,9):
                total = F()
                for i in range(n+1):
                    for j in range(n-i+1):
                        count = (i,j,n-i-j)
                        permutations = comb(n,i)*comb(n-i,j)
                        mass = F(permutations*prod(w**l for w,l in zip(weights,count)),5**n)
                        total += mass/permutations
                assert total <= (1-unequal/2)**(n//2) <= ((1+p)/2)**(n//2)
                tests += 1
    print("Order probability bounds",tests)


if __name__ == "__main__":
    check_bayes()
    check_centering()
    check_translation()
    check_orders()
    print("All finite comparisons passed.")
