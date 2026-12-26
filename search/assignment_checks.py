"""Exact finite checks for the coverage and pivotal-count proofs.

Standard library. The labels of the elements of a subset are represented
by its bit mask. All probability calculations use exact rational arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, factorial, perm, prod


def submasks(t):
    m = t
    while True:
        yield m
        if m == 0:
            return
        m = (m-1) & t


def marks(r, law, b):
    out = Counter()
    for t, w in law.items():
        for m in submasks(t):
            out[m] += F(w,sum(law.values())) * b**m.bit_count() * (1-b)**(t ^ m).bit_count()
    assert sum(out.values()) == 1
    return {m:p for m,p in out.items() if p}


def stats(r, law, n):
    # Enumerate training multisets, then account for their distinct orders.
    scores = [[0]*5 for _ in range(2**r)]
    for train in combinations_with_replacement(law,n):
        hist = Counter(train)
        weight = (factorial(n)//prod(factorial(k) for k in hist.values())
                  * prod(law[z] for z in train))
        covered = double = 0
        for z in train:
            double |= covered & z
            covered |= z
        unique = [z & ~double for z in hist if z & ~double]
        for m in submasks(covered):
            tau = sum((z&m)>0 for z in unique)
            for k in range(min(tau,4)+1):
                scores[m][k] += weight*perm(tau,k)
    return scores


def check_pivots():
    cases = levels = identities = bounds = 0
    families = []
    for r in range(1,4):
        for size in (2,3):
            for draw in combinations_with_replacement(range(1<<r),size):
                families.append((r,Counter(draw)))
    for r in range(4,7):
        families.append((r,Counter(1<<i for i in range(r))))
        families.append((r,Counter((1<<i)|(1<<((i+1)%r)) for i in range(r))))
        families.append((r,Counter([0,1,1,2,2,4,8,15,(1<<r)-1])))
    families.append((4,Counter([1,2,4,8,15,3,12])))
    for r, law in families:
        total = sum(law.values())
        p = [F(sum(w for z,w in law.items() if z>>i & 1),total) for i in range(r)]
        uniform = (len(set(law.values()))==1
                   and len(set(z.bit_count() for z in law))==1
                   and len(law)==comb(r,next(iter(law)).bit_count()))
        scores = [stats(r,law,n) for n in range(8)]
        for b in (F(1,2),F(2,3),F(1)):
            mass = marks(r,law,b)
            g = []
            for n, vals in enumerate(scores):
                f = [sum(w*vals[z][k] for z,w in mass.items())/total**n for k in range(5)]
                g.append(f[0])
                # Inclusion-exclusion directly on the marked test gives g_n.
                alt = sum(w*sum((-1)**s.bit_count()*F(sum(a for z,a in law.items()
                                  if not (z&s)),total)**n for s in submasks(m))
                          for m,w in mass.items())
                assert f[0] == alt
                if n:
                    assert f[1] == n*(g[-1]-g[-2])
                    identities += 1
                if n>=2:
                    assert n*(n-1)*(g[-1]-2*g[-2]+g[-3]) <= f[2]
                    identities += 1
                for l in range(1,min(n,4)+1):
                    limit = perm(n,l)*factorial(l)*b*sum(
                        x**(l+1)*(1-x)**(n-l) for x in p)
                    assert f[l] <= limit
                    bounds += 1
                if uniform:
                    j = next(iter(law)).bit_count()
                    assert g[-1] <= (1-b*(1-F(j,r))**n)**j
                    levels += 1
            cases += 1
    return cases, levels, identities, bounds


def check_taylor():
    # The identities for a fixed integer target precede Poisson averaging.
    tests = 0
    for g in ([F(i,13) for i in range(13)],
              [F((i*i+3*i)%7,8) for i in range(13)],
              [1-F(3,5)**i for i in range(13)]):
        for n in range(1,12):
            for N in range(13):
                correction = sum(max(0,(k+1-N) if k<n else (N-k-1)) *
                                  (g[k+2]-2*g[k+1]+g[k]) for k in range(11))
                assert g[N] == g[n] + (N-n)*(g[n+1]-g[n]) + correction
                tests += 1
    return tests


def finite_axis():
    total = 0
    for n in range(1,10):
        for r in range(1,n+2):
            for b in (F(1,2),F(2,3),F(1)):
                # Empty test or one singleton, conditioned on the first row.
                p = F(1,n+1)
                success = (1-r*p) + r*p*(b*(1-(1-p)**n)+(1-b))
                assert 1-success == b*r*F(n**n,(n+1)**(n+1))
                total += 1
    return total


if __name__ == "__main__":
    print("Cases, uniform levels, first/second differences, factorial moments",
          check_pivots())
    print("Discrete Taylor identities",check_taylor())
    print("Singleton law checks",finite_axis())
    print("All exact coverage checks passed.")

