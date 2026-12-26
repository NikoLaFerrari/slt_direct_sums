from functools import lru_cache
from itertools import combinations
def prove(n,d):
 full=(1<<(1<<n))-1
 patterns=[]
 for js in combinations(range(n),d):
  mask=sum(1<<j for j in js)
  patterns.append([sum(1<<x for x in range(1<<n) if (x&mask)==y) for y in range(1<<n) if (y&mask)==y])
 nbr=[sum(1<<(x^1<<i) for i in range(n)) for x in range(1<<n)]
 @lru_cache(None)
 def solve(g):
  while 1:
   old=g
   for x,m in enumerate(nbr):
    if (m&g).bit_count()<d:g&=~(1<<x)
   if g==old:break
  if (g&required)!=required:return 0
  choice=None
  for cells in patterns:
   if not all(g&y for y in cells):continue
   can=[w for w in cells if not w&required]
   if choice is None or len(can)<len(choice):choice=can
  if choice is None:return g
  for w in choice:
   ans=solve(g&~w)
   if ans:return ans
  return 0
 for a in range(d,n+1):
  required=1|sum(1<<(1<<j) for j in range(a))
  g=full&~(nbr[0]&~required)
  solve.cache_clear()
  out=solve(g)
  print(n,d,a,out,solve.cache_info())
  if out:return out
if __name__=='__main__':
 for d in [3,4]:prove(5,d)
