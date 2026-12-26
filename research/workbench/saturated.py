from itertools import product,combinations,permutations
from collections import Counter
def adjacent(h,j,size):
 return [h[:j]+(v,)+h[j+1:] for v in range(size) if h[j]!=v]
def supports(t,b,cap=100):
 # A binary layer of a deletion-robust saturated support is a union of
 # ternary faces through the center, indexed by a downward closed ideal.
 r=t+b
 axes=range(r)
 sizes=(3,)*t+(2,)*b
 limits=range(1<<t)
 masks=[m for m in range(1<<(1<<t)) if all(not m>>i&1 or all(m>>(i^(1<<j))&1 for j in range(t) if i>>j&1) for i in limits)]
 sets=[{w for w in product(range(3),repeat=t) if m>>sum(1<<i for i,v in enumerate(w) if v<2)&1} for m in masks]
 corners=list(product(range(2),repeat=b))
 actions=[]
 for a in permutations(range(t)):
  for d in permutations(range(b)):
   for x in product(range(2),repeat=b):
    actions.append((a,d,x))
 def canonical(hs):
  return min(tuple(sorted(tuple(h[i] for i in a)+tuple(h[t+j]^e for j,e in zip(d,x)) for h in hs)) for a,d,x in actions)
 seen=set()
 for choice in product(sets,repeat=1<<b):
  if sum(map(len,choice))>cap:continue
  if len(corners)>1 and any(len(z)>len(choice[0]) for z in choice[1:]):continue
  H={h+z for z,q in zip(corners,choice) for h in q}
  if not H or any(len({h[j] for h in H})!=s for j,s in enumerate(sizes)):continue
  valid=True
  for h in H:
   dirs=[j for j,s in enumerate(sizes) if any(v in H for v in adjacent(h,j,s))]
   if len(dirs)<3 and (len(dirs)<2 or any(j>=t or h[j]==2 for j in dirs)):
    valid=False;break
  if not valid:continue
  key=canonical(H)
  if key in seen:continue
  seen.add(key)
  yield key
if __name__=='__main__':
 for r in (3,4,5):
  for t in range(r+1):
   if r==5:continue
   print(t,r-t,Counter(len(h) for h in supports(t,r-t,60)),flush=True)
