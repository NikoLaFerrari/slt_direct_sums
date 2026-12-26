from itertools import product,permutations,combinations
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def perms(b):return [[v^sum(((x>>i)&1)<<p[i] for i in range(b)) for x in range(1<<b)] for p in permutations(range(b)) for v in range(1<<b)]
def orbit(b,s):
 words=[x for x in range(1<<b) if s>>x&1]
 return {sum(1<<t[x] for x in words) for t in perms(b)}
def info(b,m):
 words=[x for x in range(1<<b) if m>>x&1]
 def sh(k):return sum(len({x&g for x in words})==1<<k for g in range(1<<b) if g.bit_count()==k)
 d=Counter(sum(1 for i in range(b) if m>>(x^1<<i)&1) for x in words)
 return sh(3),sh(2),sh(1),m.bit_count(),d[2],min(d)
def uniq(b):
 seen=set()
 for m in range(1,(1<<(1<<b))-1):
    if m in seen:continue
    seen.update(orbit(b,m))
    p=info(b,m)
    if p[-1]>=2:yield m,p
if __name__=='__main__':
 L=list(uniq(4));print(Counter(t[0] for m,t in L))
 for m,t in sorted(L,key=lambda z:z[1]):
    if t[0]<=1: print(m,*t)
