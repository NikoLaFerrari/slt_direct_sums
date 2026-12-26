from itertools import permutations
from collections import Counter
import sys
def grid(a,b):
 size=a*b
 lines=[sum(1<<p for p in range(size) if p//b==i) for i in range(a)]+[sum(1<<p for p in range(size) if p%b==j) for j in range(b)]
 def peel(x):
  while 1:
   old=x
   for m in lines:
    if (x&m).bit_count()==1:x &= ~m
   if x==old:return x
 def cycles(x):
  return {y for y in range(x+1) if not (y&~x) and not any((y&m).bit_count()%2 for m in lines)}
 def depth(x):
  r=0;z=0
  while x&~z:
   r+=1
   t=(x&~z)&-(x&~z)
   while 1:
    old=t
    for m in lines:
     if (t&m):t|=x&m
    if old==t:break
   z|=t
  return x.bit_count()+r-sum(1 for m in lines if x&m)
 core=[peel(x) for x in range(1<<size)]
 vals=[x for x,c in enumerate(core) if c and c==x]
 ds={x:depth(x) for x in vals}
 seen=set();reps=[];orb={}
 for x in vals:
  if x in seen:continue
  reps.append(x)
  for s in permutations(range(a)):
   for t in permutations(range(b)):
    y=sum(1<<(s[p//b]*b+t[p%b]) for p in range(size) if x>>p&1)
    seen.add(y);orb[y]=x
 def fails(ax,bx,zx=None):
   x=ax;y=bx;z=ax^bx if zx is None else zx
   while x|y|z:
    xx=core[x&(y|z)];yy=core[y&(x|z)];zz=core[z&(x|y)]
    if (xx,yy,zz)==(x,y,z):return False
    x,y,z=xx,yy,zz
   return True
 return locals()
if __name__=='__main__':
 for a,b in [(3,3),(3,4),(4,4)]:
  globals().update(grid(a,b));print(a,b,len(reps),len(vals))
  stats=Counter()
  for ax in reps:
   for bx in vals:
    if ds[ax]>ds[bx]:continue
    if fails(ax,bx):stats[ds[ax],ds[bx],(ax^bx).bit_count(),depth(ax|bx)]+=1
  print(stats.most_common(24));print('min',min((x+y,x,y,z,n) for x,y,z,n in stats))

