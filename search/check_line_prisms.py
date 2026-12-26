"""Audit the local line inequalities in the exclusion of TBBQ.

A and C are the two cost-two slices (ordered private and central).
The other private slice B agrees with A off C. Enumerate every subset of C
for B, using label symmetries only to normalize A. The independent
dimension check uses all even vectors in each layer of the pure graph.
"""
from functools import lru_cache
from itertools import product, permutations, combinations
from collections import Counter
from pure_support import EVEN, LINES
from box_parity import SPACES


@lru_cache(None)
def properties(wordset):
    ms=tuple((wordset>>(9*i))&511 for i in range(4))
    if not any(ms) or any(m and m not in SPACES for m in ms):
        return None
    union=repeated=0
    for m in ms:
        repeated |= union&m
        union |= m
    if union!=repeated:
        return None
    span={0}
    cost=0
    for m in ms:
        z=SPACES.get(m,(0,))
        cost+=len(z).bit_length()-1
        span={x^y for x in span for y in z}
    even=all(m in EVEN for m in ms) and (ms[0]^ms[1]^ms[2]^ms[3])==0
    return cost,cost-(len(span).bit_length()-1),even


def rank_four(a,b,c):
    words=[(q,e//3,e%3,t) for t,m in enumerate([a,b,c]) for q in range(4)
           for e in range(9) if m>>(9*q+e)&1]
    from search_ds import core
    return bool(core(words))


def check():
    cycles=[z for z in EVEN if z]
    prisms=[(z<<(9*i)) | (z<<(9*j)) for z in cycles for i,j in combinations(range(4),2)]
    cases=Counter()
    for size in (4,6):
        cycle=next(z for z in cycles if z.bit_count()==size)
        a=cycle|(cycle<<9)
        for c in prisms:
            bits=c
            while True:
                b=(a&~c)|bits
                stats=properties(b)
                if stats:
                    cost,dim,even=stats
                    if cost<=4 and not even:
                        if cost<4 or dim<=1:
                            assert rank_four(a,b,c), (a,b,c,stats)
                            cases[cost,dim]+=1
                if not bits:break
                bits=(bits-1)&c
    return cases

if __name__=="__main__":
    print("Every small non-even private slice in the audited cases forces rank four:",dict(check()))
