#!/usr/bin/env python3
"""Finite checks for One complete word and slowly growing families of words."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import comb
from random import Random


def chain(d):
    return Q(4,3) if d == 1 else Q(comb(d,d//2))


def chains():
    count = 0
    for d in range(2, 60):
        for k in range(d+1):
            assert comb(d,k) <= chain(d)
            for l in range(k+1, d+1):
                assert Q(2*comb(d,k), comb(l,k)) <= chain(d)
                count += 1
    print("Off-diagonal chain coefficients", count)
    for t in range(41):
        for m in (2,3,7,100):
            b = Q(m-1,m)
            M = 1+b
            p = 2*b/M
            left = sum(comb(t,i)*b**i*(1-b)**(t-i)*chain(i) for i in range(t+1))
            right = M**t*sum(comb(t,i)*p**i*(1-p)**(t-i)*chain(i)/2**i
                             for i in range(t+1))
            assert left == right
    print("Exact binomial tilts", 41*4)


def ordering():
    # Orderings of a binary three-cube. The mismatch with a truth is xor.
    n = 8
    ct = 0
    for order in permutations(range(n)):
        by_k = [0]*4
        for w in range(n):
            closed = set()
            answers = set()
            for S in range(n):
                v = next(x for x in order if not (x^w)&S)
                A = n-1-(v^w)
                assert S & ~A == 0
                assert v == next(x for x in order if not (x^w)&A)
                answers.add(v)
                if A==S:
                    closed.add(S)
                    by_k[S.bit_count()] += 1
            assert closed == {n-1-(v^w) for v in answers}
        assert by_k == [comb(3,k)*2**k for k in range(4)]
        ct += 1
    print("Priority orderings and truths", ct, ct*n)


def compare():
    rng = Random(26035)
    ct = 0
    for m,s in [(2,6),(3,4),(4,4)]:
        words = list(product(range(m), repeat=s))
        for _ in range(8):
            rng.shuffle(words)
            w = rng.choice(words)
            agree = [sum((x==y)<<i for i,(x,y) in enumerate(zip(w,v))) for v in words]
            for k in range(1,s):
                l = s-k
                candidates = set()
                all_competitors = []
                reads = [0]*len(words)
                for S in range(1<<s):
                    if S.bit_count()!=k:
                        continue
                    compatible = [i for i,A in enumerate(agree) if not S&~A]
                    good = [i for i in compatible if agree[i]==S]
                    other = [i for i in compatible if agree[i]!=S and
                             4*(s-agree[i].bit_count()) >= l]
                    assert len(compatible) == m**l and len(good) == (m-1)**l
                    assert not candidates.intersection(good)
                    candidates.update(good)
                    all_competitors.extend(other)
                    for i in other:
                        reads[i] += 1
                    if min(compatible) in good:
                        assert not other or min(good)<min(other)
                    discarded = sum(comb(l,d)*(m-1)**d for d in range(l+1) if 4*d<l)
                    assert len(good)+len(other)+discarded == len(compatible)
                    ct += 1
                assert max(reads)<=comb(s-((l+3)//4),k)
                assert not candidates.intersection(all_competitors)
    print("Candidate and competitor comparisons",ct)


def unique():
    ct = 0
    for r in range(1,6):
        for k in range(r+1):
            sets = [x for x in range(1<<r) if x.bit_count()==k]
            for e in range(k,r+1):
                upper = [x for x in range(1<<r) if x.bit_count()==e]
                for mask in range(1,1<<len(sets)):
                    family = [S for j,S in enumerate(sets) if (mask>>j)&1]
                    occ = {U:sum(not S&~U for S in family) for U in upper}
                    hits = sum(sum(not S&~U and occ[U]==1 for U in upper) for S in family)
                    assert hits == sum(h==1 for h in occ.values())
                    avg = Q(hits,len(family)*comb(r-k,e-k))
                    assert avg <= Q(comb(r,k),len(family)*comb(e,k))
                    ct += 1
    print("Nonempty families tested for unique supersets",ct)


def graphs():
    ct = 0
    for n in range(1,6):
        edges = list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            E = [(i,j) for k,(i,j) in enumerate(edges) if (mask>>k)&1]
            A = max(s.bit_count() for s in range(1<<n)
                    if all(not ((s>>i)&(s>>j)&1) for i,j in E))
            assert (n+2*len(E))*A >= n*n
            if n>=2*A:
                assert len(E)*4*A>=n*n
            for w in ([1]*n,list(range(1,n+1)),list(range(n,0,-1))):
                assert A*(sum(x*x for x in w)+2*sum(w[i]*w[j] for i,j in E))>=sum(w)**2
            ct += 1
    print("Graphs and three mass assignments per graph",ct)


if __name__=="__main__":
    chains()
    ordering()
    compare()
    unique()
    graphs()
