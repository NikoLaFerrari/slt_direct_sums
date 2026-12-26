from itertools import product,combinations
from functools import lru_cache
import sys
sys.path.insert(0,'project/search')
from search_ds import core,projection
from collections import Counter
@lru_cache(None)
def graphs(x):
 out=[]
 y=x
 while y:
  if len(core({divmod(e,4) for e in range(16) if y>>e&1}))==y.bit_count():out.append(y)
  y=(y-1)&x
 return out
ns=Counter(); a0=Counter(); n=0
for l in open('final104.txt'):
 p,q,r,s=map(int,l.split())
 a,b,c,d=p|q,r|s,p|r,q|s
 z=sorted([len(graphs(x)) for x in [p,q,r,s]])
 a0[tuple(z)]+=1
 for m,h,j,k in product(*map(graphs,(p,q,r,s))):
  if (m|h,j|k,m|j,h|k)!=(a,b,c,d):continue
  n+=1
  data=[m,h,m^h,j,k,j^k,m^j,h^k]
  tab=[divmod(idx,3)+divmod(e,4) for idx,x in enumerate(data) for e in range(16) if x>>e&1]
  why=[]
  for axes in combinations(range(4),3):
   if core(projection(w,axes) for w in tab):why.append(axes)
  ns[tuple(why)]+=1
print(n,a0,ns)
