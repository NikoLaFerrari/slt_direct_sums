from pathlib import Path
from itertools import combinations_with_replacement
from functools import lru_cache
from collections import Counter,defaultdict
import sys

def opt(tar, mx=9, true=False):
 def bound(t,j):
    if t==0:return 40
    return max(1,3*j+tar[t])
 # Min w for given tau, active r and upper k
 table=defaultdict(set)
 for l in open('orbitall.txt'):
    t,m,n,f,j=map(int,l.split());
    if m==255:continue
    table[t].add(j)
 M=10*(3*mx-2)
 @lru_cache(None)
 def mins(q,k):
    # smallest total W at a fixed sum t and sum R
    if q==0:return {(0,0):0}
    out={}
    atom=atoms(k)
    for (t,r),w in mins(q-1,k).items():
        for (u,s),v in atom.items():
            if t+u>10:continue
            p=(t+u,r+s)
            if out.get(p,10000)>w+v:out[p]=w+v
    return out
 @lru_cache(None)
 def atoms(k):
    x={}
    for t,js in table.items():
        for j in js:
            for r in range(1,min(k,j)+1):
                w=max(r,bound(t,j));x[t,r]=min(x.get((t,r),20000),w)
    return x
 @lru_cache(None)
 def rmax(q,k):
    r=[-10000]*(M+1)
    for (t,s),w in mins(q,k).items():
        if w<=M:r[w]=max(r[w],s)
    for i in range(1,M+1):r[i]=max(r[i],r[i-1])
    return r
 alive={}
 for k in range(1,11):
    for a,b,c in combinations_with_replacement(range(3,mx+1),3):
        if b==3:continue
        res=[]
        for w in range(k,k*(a+b+c-2)+1):
            d=rmax(a,k)[w]+rmax(b,k)[w]+rmax(c,k)[w]-2*k-w
            if d>=0:res.append((w,d))
        if res:alive[a,b,c,k]=(res[0],res[-1],max(d for s,d in res))
 return alive
if __name__=='__main__':
 for b in [[10,2,-6,-14],[10,4,-3,-8,-12],[10,4,-2,-6,-10,-14,-18],[10,4,-3,-6,-10,-14],[10,4,-2,-8,-12,-15],[10,4,-2,-7,-12,-16],[10,4,-2,-7,-11,-15],[10,4,-2,-7,-10,-14]]:
    r=opt((b+[-20]*11)[:11])
    print(b,len(r), sorted(r.items())[:5],flush=True)
