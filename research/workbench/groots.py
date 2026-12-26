from itertools import product, combinations, permutations
from collections import Counter
import math
def forests(m,max_nonroot):
    for h in range(max_nonroot+1):
        for N in combinations(range(m),h):
            for P in product(range(m),repeat=h):
                parent=dict(zip(N,P))
                ls=[]
                for x in range(m):
                    v=1<<x
                    while x in parent:
                        x=parent[x]
                        if v>>x&1:break
                        v|=1<<x
                    else:
                        ls.append(v)
                        continue
                    break
                else:
                    yield tuple(sorted(ls))
def reindex(f,rec):
    return tuple(sorted(sum((1<<j) for i,j in enumerate(rec) if e>>i&1) for e in f))
def orbitreps(T,m):
    seen=set()
    for f in T:
        if f not in seen:
            yield f
            seen.update(reindex(f,p) for p in permutations(range(m)))
def select(m,r):
    T=list(forests(m,r))
    reps=list(orbitreps(T,m))
    n=len(T)
    print('all and types',m,n,len(reps),reps,flush=True)
    full=(1<<m)-1
    all_f=(1<<n)-1
    has=[0]*(1<<m)
    for i,f in enumerate(T):
        for e in f:has[e]|=1<<i
    has[0]=all_f
    cover=[]
    for s in range(1<<m):
        row=[]
        for t in range(1<<m):
            a=s^t
            out=0
            e=a
            while True:
                out|=has[e|t]
                if not e:break
                e=(e-1)&a
            row.append(out)
        cover.append(row)
    sets=sorted(range(1,full+1),key=lambda s:(-s.bit_count(),s))
    hist=Counter()
    for a in reps:
        for i,b in enumerate(T):
            z=all_f
            ab={x|y for x in (0,)+a for y in (0,)+b}
            ab=sorted(ab,key=lambda x:-x.bit_count())
            for j,s in enumerate(sets):
                w=0;c=cover[s]
                for x in ab:
                    if x&s==x:
                        w|=c[s^x]
                        if (w&z)==z:break
                z&=w
                if not z:
                    hist[j]+=1;break
            else:
                print("success",a,b,T[(z&-z).bit_length()-1]);return
    print("none",sum(hist.values()),max(hist),hist)
if __name__=="__main__":select(7,3)

