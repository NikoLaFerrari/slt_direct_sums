from math import comb
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product
@lru_cache(None)
def bal(n,k):return sum(i-i//k for i in range(n))
@lru_cache(None)
def tri_bound(b,k):
 if not b:return 0
 n=next(n for n in range(2,2*k+1) if bal(n,k)>=b)
 return max(tri_bound(b-d,k)+bal(d,k-1) for d in range(1,2*b//n+1))
def up(b):return tri_bound(b,7)
@lru_cache(None)
def data():
 H=[]
 for b in range(85):
    p=15+b+up(b)
    for t in range(15):
        c=66+2*b+2*t
        y=1+t+bal(t,7)
        n=p+y
        if n>c:H.append((c,p,y,b,t))
 return H
# m,n are sizes of the two forced cube families, u,v of the other side.
def possible(m,n,u,v,save=False):
 if not (m+n and u+v):return False
 out=[]
 for c,p,y,b,t in reversed(data()):
    c4max=min(42-2*m+10*v,2*y-8*m,26*v)
    c5max=min(26*u,35+16*u-n)
    if c4max+c5max<c:continue
    if c+8*(m+n)>p+y:continue
    if c>182+6*u+10*v-2*m-4*n:continue
    if c>231+7*u+6*v-4*(m+n):continue
    if c>56+22*u+16*v-(m+n):continue
    c4=min(c,c4max);c5=c-c4
    if c5max<c5 or c5+(c4+1)//2>p-8*n-4*m:continue
    if c5+(c4+1)//2+4*n+m>161+6*u+5*v:continue
    if not save:return True
    out.append((b,t,c5,c5max,c4,p,y))
 return out if save else False
if __name__=='__main__':
 print(len(data()),max(p+y-c for c,p,y,b,t in data()))
 cases=[(m,n)for m in range(22)for n in range(36) if m+n<=27]
 pairs=[(m,n,u,v)for m,n in cases for u,v in cases if (m,n)<=(u,v) and possible(m,n,u,v) and possible(u,v,m,n)]
 print(len(pairs));print(pairs[:5],pairs[-5:]);print(Counter(m+n+u+v for m,n,u,v in pairs))
