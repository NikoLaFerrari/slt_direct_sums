from itertools import permutations
def make(a,b):
 size=a*b
 lines=[sum(1<<p for p in range(size) if p//b==i) for i in range(a)]+[sum(1<<p for p in range(size) if p%b==j) for j in range(b)]
 def peel(x):
  while 1:
   old=x
   for m in lines:
    if (x&m).bit_count()==1:x &= ~m
   if x==old:return x
 core=[peel(x) for x in range(1<<size)]
 vals=[x for x,c in enumerate(core) if c and c==x]
 seen=set();reps=[]
 for x in vals:
  if x in seen:continue
  reps.append(x)
  for s in permutations(range(a)):
   for t in permutations(range(b)):
    seen.add(sum(1<<(s[p//b]*b+t[p%b]) for p in range(size) if x>>p&1))
 print('grid',a,b,len(vals),len(reps))
 for ax in reps:
  for bx in vals:
   x=ax;y=bx;z=ax^bx
   while x|y|z:
    xx=core[x&(y|z)];yy=core[y&(x|z)];zz=core[z&(x|y)]
    if (xx,yy,zz)==(x,y,z):break
    x,y,z=xx,yy,zz
   else:
    print('FAIL',ax,bx)
    for i in range(a):print(''.join('.ABX'[(ax>>p&1)+2*(bx>>p&1)] for p in range(i*b,i*b+b)))
    return
 print('ok')
if __name__=='__main__':
 for a,b in [(3,3),(3,4),(4,4)]:make(a,b)

