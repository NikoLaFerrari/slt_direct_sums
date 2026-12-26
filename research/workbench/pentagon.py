from satinspect import *
from functools import lru_cache
import sys
u=38761303
S=legal(u)
P=list(combinations(range(5),2))
I=range(5)
tips=[13,14,22,19,25]
mask=[1<<P.index(tuple(neighbors(u)[v])) for v in tips]
X=[next(x for x,y,z in S if x>>v&1 and not (z&m)) for v,m in zip(tips,mask)]
def code(vals):return sum(1<<j for j,z in enumerate(vals) if z)
def vec(x,j):
    m=code(not (w&~x) for w in X)
    b=code(j&q for q in mask)
    assert b|m==code(x>>v&1 for v in tips)
    return (m,b)
cost={}
for x,y,j in S:
    mb=vec(x,j)
    cost[mb]=min(cost.get(mb,100),j.bit_count())
print('signatures',len(cost))
def part(n):
 if n==0:yield ()
 else:
    for r in part(n-1):
        for k in range(max(r,default=-1)+2):yield r+(k,)
def profile(P):return tuple(code(t==j for t in P) for j in range(max(P)+1))
def lower(p):
    groups=profile(p)
    same=code(p[i-1]==p[(i+1)%5] for i in I)
    # Demands: each tip needs at least 2 supporting rows.
    # Where both exceptions at its neighbors share a row,
    # demand at least two other rows with normal membership,
    # unless some other row is eligible for the exception.
    D=[2]*5+[2*int(same>>i&1) for i in I]
    def make(g):
        vals={}
        block=code((g>>((i-1)%5)&1) and (g>>((i+1)%5)&1) for i in I)
        for (m,b),c in cost.items():
            if g&~m:continue
            val=tuple([(m|b)>>i&1 for i in I]+[0 if block>>i&1 or not same>>i&1 else 2 if (m>>i)&1 else (b>>i&1) for i in I])
            if not any(val):continue
            if c<vals.get(val,(100,))[0]:vals[val]=(c,m,b)
        return tuple(sorted((c,v,m,b) for v,(c,m,b) in vals.items()))
    tables=[make(g) for g in groups]+[make(0)]
    @lru_cache(None)
    def rec(k,d):
        if k==len(groups) and not any(d):return 0,()
        best=100,()
        for c,v,m,b in tables[k]:
            if c>=best[0]:break
            e=tuple(max(0,x-y) for x,y in zip(d,v))
            if k==len(groups) and e==d:continue
            h,r=rec(min(k+1,len(groups)),e)
            if h+c<best[0]:best=h+c,((c,m,b),)+r
        return best
    return rec(0,tuple(D))
def canon(p):
 def enc(p):return tuple(dict.fromkeys(p).keys()).__len__()
 def ren(s):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in s)
 return min(ren(s[i:]+s[:i]) for i in I for s in (p,p[::-1]))
if __name__=='__main__':
 pool=sorted(set(map(canon,part(5))))
 info={}
 for p in pool:
    info[p]=lower(p)
    print(p,info[p],flush=True)
 total=[(info[canon(p)][0]+info[canon(q)][0],p,q) for p in pool for q in part(5) if len(set(zip(p,q)))==5]
 print('minimum',min(total),Counter(m for m,p,q in total))
