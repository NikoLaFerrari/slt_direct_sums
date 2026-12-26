from reduce_profiles import *
from functools import lru_cache
import sys
@lru_cache(None)
def tup(a,b):
    from itertools import permutations
    return min((cp.canonical_labels([a[i] for i in order]),cp.canonical_labels([b[i] for i in order])) for order in permutations(range(len(a))))
def canon(t):
    return min(tuple(sorted(tup(a,b) for a,b in t)),tuple(sorted(tup(b,a) for a,b in t)))
def counts(base,extras,keep=lambda x: True,show=False):
    totals=Counter();seen=set();direct=set(); allp=[]
    for p in base:
        imgs=list(images(p))
        if any(disallowed(name(t,s),extras) or not keep(name(t,s)) for t in imgs for s in (0,1)):continue
        totals[sum(len(a)==4 for a,b in p)]+=1
        allp.append(p)
        seen.update(canon(t) for t in imgs)
        if all(all(len(set(p))<len(p) for p in s) or any(len(set(p))==1 for p in s) for s in p):direct.add(canon(p))
    print(sum(totals.values()),totals,len(seen),Counter(sum(len(a)==4 for a,b in p) for p in seen))
    assert seen==direct
    print("XX",Counter(tuple(sorted((name(t,0).count('C'),name(t,1).count('C')))) for t in seen))
    if show:
        for i in [6,7,8]:
            reduced=[t for t in seen if sum(len(a)==4 for a,b in t)==i]
            print(i,Counter(tuple(sorted([name(t,0).rstrip('C')[:2],name(t,1).rstrip('C')[:2]])) for t in reduced))
            print(i,'six',Counter(name(t,s) for t in reduced for s in (0,1) if name(t,s).count('C')==2))
            print(i,'all',Counter(name(t,s) for t in reduced for s in (0,1) if name(t,s).count('C')<2))
    return allp
if __name__=='__main__':
    base=list(base_profiles())
    extras=['PP'+'T'*i+'B'*(6-i) for i in range(2,7)]
    r=counts(base,[])
    for i in (2,3,4,5):r=counts(r,extras[:i],show=i==5)
    counts(r,extras,lambda n: n.count('C')<2)
