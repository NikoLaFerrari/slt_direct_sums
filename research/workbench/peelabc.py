from satinspect import *
from itertools import product
import sys
T=list(product(range(3),repeat=3))
chg=[[ [T.index(tuple(a if j==i else h[j] for j in range(3))) for a in range(3) if a!=h[i]] for i in range(3)] for h in T]
def neighbors3(K,t,v):
 return [[(y,v) for y in ys if K[y]>>v&1] for ys in chg[t]]+ [[(t,v^1<<i)] if K[t]>>(v^1<<i)&1 else [] for i in range(5)]
def solve(u,extra=False):
 K=[u[a]&u[3+b]&u[6+c] for a,b,c in T]
 dx=defaultdict(list)
 for t,h in enumerate(T):
    for i,a in enumerate(h):dx[3*i+a].append(t)
 def valid(K):return all(onion(K[t] for t in dx[j])==u[j] for j in range(9))
 def peel(K):
    while True:
        alt=False
        for t in range(27):
            for v in bits(K[t]):
                if sum(bool(s) for s in neighbors3(K,t,v))<5:
                    K[t]^=1<<v;alt=True
        if not alt:return valid(K)
        if not valid(K):return False
 assert peel(K)
 req=[0]*27
 for j in range(9):
    for t in dx[j]:
        req[t]|=K[t]&~onion(K[s] for s in dx[j] if s!=t)
 def can(F,K):return valid(K) and all(not n&~m for n,m in zip(F,K))
 def propagate(F,K):
    while True:
        alt=False
        for t in range(27):
            for v in bits(F[t]):
                opts=[s for s in neighbors3(K,t,v) if s]
                if len(opts)<5:return False
                if len(opts)==5:
                    for s in opts:
                        if len(s)!=1:continue
                        y,x=s[0]
                        if not (F[y]>>x&1):F[y]|=1<<x;alt=True
        if not alt:return True
 def contradiction(F):
    arr=Counter(t for m in F for t in bits(tt(m)))
    if max(arr.values(),default=0)>1:return 'triple'
    for i,j in combinations(range(3),2):
        vals=defaultdict(int)
        for t,h in enumerate(T):vals[h[i],h[j]]|=F[t]
        for idx in range(10):
            edges=[p for p,v in vals.items() if profile(v)>>idx&1]
            parent=list(range(6))
            for y,x in edges:
                a,b=parent[y],parent[x+3]
                if a==b:return 'cycle'
                parent=[a if p==b else p for p in parent]
    return ''
 if reason:=contradiction(req):return 'forced-'+reason
 assert propagate(req,K)
 if reason:=contradiction(req):return 'closure-'+reason
 if extra:
    for t in range(27):
        for v in bits(K[t]^req[t]):
            KK=K.copy();KK[t]^=1<<v
            if not peel(KK):req[t]|=1<<v
    if reason:=contradiction(req):return 'avoid-'+reason
 if extra:print('survivor',u,sum(m.bit_count() for m in req),sum(m.bit_count() for m in K),flush=True)
 return 'left'
if __name__=='__main__':
 print(Counter(solve([int(s) for s in l.split()],len(sys.argv)>2) for l in open(sys.argv[1])))
