from small_cube import *
import json
from itertools import permutations
def parts(n):
 def rec(k,t,maxv):
    if k==n:
        if maxv+1<n:yield t
        return
    for v in range(maxv+2):yield from rec(k+1,t+(v,),max(v,maxv))
 return list(rec(0,(),-1))
@lru_cache(None)
def tables(q):
 p=parts(q)
 return [(a,b) for a,b in product(p,repeat=2) if len(set(zip(a,b)))==q]
def has_cycle(ps):
 return bool(core(ps))
def mapped(pair,uv):
 return tuple((pair[0][i],pair[1][j]) for i,j in uv)
@lru_cache(None)
def const(c,s):
 return len({c[i] for i in s})<=1
def can(axes,cells):
 # Each component must have rank sum <= 2.
 return True
def run(T):
 sizes=[1+max(t[j] for t in T) for j in range(3)]
 comps=sorted(eqparts(T),key=len,reverse=True)
 groups=[(tuple(tuple(sorted({a[j] for a in c})) for j in range(3)),c) for c in comps]
 # If a component uses the whole alphabet on any axis neither marginal
 # is constant. Thus every pair must be acyclic on both sides.
 forced=[c for r,c in groups if any(len(z)==n for z,n in zip(r,sizes))]
 choices=[tables(n) for n in sizes]
 ok={}
 for i,j in combinations(range(3),2):
    ok[i,j]=set()
    U=[tuple(sorted({(w[i],w[j]) for w in c})) for c in forced]
    for a,b in product(choices[i],choices[j]):
        if any(has_cycle(mapped((a[s],b[s]),u)) for s in range(2) for u in U):continue
        ok[i,j].add((a,b))
    if not ok[i,j]:return False
 for a,b in ok[0,1]:
    for c in choices[2]:
        if (a,c) not in ok[0,2] or (b,c) not in ok[1,2]:continue
        pats=[a,b,c]
        if all(any(all(const(pats[j][s],r[j]) for j in range(3)) for s in range(2)) or
                  all(not has_cycle({(pats[i][s][w[i]],pats[j][s][w[j]]) for w in cells}) for i,j in combinations(range(3),2) for s in range(2)) for r,cells in groups):
            return pats
 return False
def signature(T):
 return (len(T),tuple(sorted(map(len,eqparts(T)))))
if __name__=='__main__':
 for n in (444,445):
    ds=[list(map(tuple,T)) for T in json.load(open(f'smalls-{n}.json'))]
    print(n,len(ds),[len(tables(j)) for j in [4,5]],flush=True)
    sols=[(T,r) for T in ds if (r:=run(T))]
    print('left',len(sols),Counter(signature(T) for T,r in sols),flush=True)
    if sols:print(sols[0])
