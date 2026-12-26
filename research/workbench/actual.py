import sys,math,itertools
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
pairs=list(itertools.combinations(range(5),2));trips=list(itertools.combinations(range(5),3))
@lru_cache(None)
def perm3(tr):return {sum(1<<trips.index(tuple(sorted(p[i] for i in v))) for j,v in enumerate(trips) if tr>>j&1) for p in itertools.permutations(range(5))}
def triple(m):
 return sum(1<<j for j,T in enumerate(trips) if len({w&sum(1<<i for i in T) for w in range(32) if m>>w&1})==8)
def costs():
 best=Counter();data={}
 for pat in ['costwide-*-*.log','costplane-*-*.log','costanchors-*-*.log','costauto-*-*.log','costfast*-*-*.log']:
    for g in Path('.').glob(pat):
        if g.stat().st_size>10000:continue
        out=g.read_text()
        if out.startswith('NONE '):
            v=out.split()
            if len(v)>=6:best[int(v[1])]=max(best[int(v[1])],int(v[2])+1)
 for g in Path('.').glob('quickall-*.log'):
    for l in open(g):
        t,m,n,h,j=map(int,l.split()[:5]);x=float(l.split()[6]);data[m]=(t,n,j,h);best[m]=max(best[m],math.ceil(x-1e-5))
 best[255]=100
 return data,best
if __name__=='__main__':
 data,b=costs()
 for t in range(7):
    z=sorted((b[m]-3*j,m,triple(m)) for m,(v,n,j,h) in data.items() if v==t);print('t',t,'min',z[:10],Counter(x for x,m,p in z).most_common(4))
 opts={}
 for m,(t,n,j,h) in data.items():
    for k in perm3(triple(m)):
        opts[k]=min(opts.get(k,(999,0)),(b[m]-3*j+2*t,m))
 # arbitrary t>=7 take W>=8
 for k in range(1024):
    if k.bit_count()>=7:opts[k]=(8-30+2*k.bit_count(),-1)
 @lru_cache(None)
 def opt(q,used=0):
    if not q:return (0,[])
    return min((c+d,[(m,k,c)]+a) for k,(c,m) in opts.items() if not k&used for d,a in [opt(q-1,used|k)])
 for i in range(3,6):print('q',i,opt(i))
