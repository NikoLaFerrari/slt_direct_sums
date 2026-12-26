from itertools import product, permutations, combinations, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
import sys
sys.path.insert(0,'project/search')
from search_ds import core
def graph(m,n,maximum=11):
    lists=[]
    for h in range(1<<n):
        if h.bit_count()!=1:lists.append(h)
    def rec(k,seen,odd,u,total):
        if total>maximum:return
        if k==m:
            if not odd and total:yield u
            return
        if total+odd.bit_count()>maximum:return
        for a in lists:
            if total+a.bit_count()>maximum:continue
            yield from rec(k+1,seen|a,(odd&~a)|(a&~seen),u|(a<<n*k),total+a.bit_count())
    yield from rec(0,0,0,0,0)
def bits(m):
    while m:v=m&-m;yield v.bit_length()-1;m^=v
def pairs(ok,m,n):
    if ok.bit_count()<2*max(m,n):return False
    if ok.bit_count()>=12:return False
    return all(((ok>>(n*i))&((1<<n)-1)).bit_count()>=2 for i in range(m)) and all((ok&sum(1<<(n*i+j) for i in range(m))).bit_count()>=2 for j in range(n))
def graphs(m,n):
    small=set()
    for g in graph(m,n):
        if not pairs(g,m,n):continue
        small.add(g)
    while small:
        g=min(small);small.remove(g)
        sym=[]
        for a in permutations(range(m)):
            for b in permutations(range(n)):
                mp=tuple(a[i]*n+b[j] for i,j in product(range(m),range(n)))
                x=sum(1<<mp[k] for k in bits(g))
                small.discard(x)
                if x==g:sym.append(mp)
        yield g,sym

def eqparts(points):
    cells=defaultdict(list)
    for i,w in enumerate(points):
        for j in range(len(w)):cells[j,w[:j]+w[j+1:]].append(i)
    which=list(range(len(points)))
    for c in cells.values():
        assert len(c)>1
        if len(c)==2:
            a,b=(which[i] for i in c)
            which=[b if x==a else x for x in which]
    return [[points[i] for i in range(len(points)) if which[i]==k] for k in set(which)]
def combos(m,n,k,limit=23,skip_bad_pairs=True):
    counts=Counter()
    for g,sym in graphs(m,n):
        edges=tuple(bits(g))
        pp=[divmod(e,n) for e in edges]
        comps=eqparts(pp)
        if skip_bad_pairs and any(core(c) for c in comps):continue
        poss=[]
        h=g
        while h:
            if h.bit_count()<=limit-4*(k-1):
                u=[divmod(e,n) for e in bits(h)]
                if core(u)==set(u):poss.append(h)
            h=(h-1)&g
        poss=sorted(poss,key=lambda t:(t.bit_count(),t))
        order={v:i for i,v in enumerate(poss)}
        perm=[[order[sum(1<<f[i] for i in bits(h))] for h in poss] for f in sym]
        if not poss:continue
        def rec(prev,x,y,rem):
            t=k-len(prev);low=prev[-1] if prev else 0
            if rem<2*(g^x).bit_count()+(x^y).bit_count():return
            if not t:
                if y==g:
                    if any(tuple(sorted(f[i] for i in prev))<prev for f in perm):return
                    yield tuple(poss[i] for i in prev)
                return
            for i in range(low,len(poss)):
                h=poss[i];cost=h.bit_count()
                if cost*t>rem:break
                if not prev and any(f[i]<i for f in perm):continue
                if t==1 and h|y!=g:continue
                yield from rec(prev+(i,),x|h,y|(x&h),rem-cost)
        for layers in rec(tuple(),0,0,limit):
            T=tuple((*divmod(e,n),i) for i,h in enumerate(layers) for e in bits(h))
            other=[list({(t[d],t[2]) for t in T}) for d in (0,1)]
            if skip_bad_pairs and any(len(p)>=12 or any(core(c) for c in eqparts(p)) for p in other):continue
            yield T
def signatures(m,n,k):
    total=Counter(); ok=Counter();samples=[]
    for T in combos(m,n,k):
        p=eqparts(T);sig=(len(T),tuple(sorted(map(len,p))))
        total[sig]+=1
        if any(core(c) for c in p):continue
        ok[sig]+=1;samples.append(T)
    print(m,n,k,sum(total.values()),sum(ok.values()),len(ok),ok.most_common(12),flush=True)
    return samples
if __name__=='__main__':
    import json
    for m,n,k in combinations_with_replacement((4,5),3):
        q=signatures(m,n,k)
        if q:json.dump(q,open(f'smalls-{m}{n}{k}.json','w'))
