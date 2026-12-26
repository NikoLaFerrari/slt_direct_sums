from gen_sign import *
from math import comb
from sign_counts import system,Linear,variable
def system0(shape="5014",mode='h'):
 rows=system(shape)
 t,u,b,q=map(int,shape)
 x=variable
 def le(a,b,name):
  r=Linear(a)-b
  if r:rows.append((name,r))
 def eq(a,b,name):le(a,b,name);le(b,a,name)
 def h(k,j,d,f):return x('h',k,0,j,d,0,f) if d<=k and j+d+f<=3 else Linear()
 def C(k):return x('C',k,0)
 def M(k):return x('M',k)
 def N(k):return x('N',k,0)
 for k in range(t+1):
  if 'h'in mode:
   le(h(k,0,0,0),comb(t,k),'cap h')
   eq(h(k,0,0,0),h(t-k,0,0,0),'mirror')
   for d in range(k+1):
    for f in range(2):le(h(k,1,d,f),h(k,0,d,f),'nested')
  if 'g'in mode:
   for idx,cap in zip([0,1,2,5],[1,t,t,q-1]):
    ll=tuple(int(i==idx) for i in range(6))
    eq(x('g',*ll),cap,'independent')
  if k not in (3,4):continue
  i=4-k; s=1-i
  r=t-k
  le(M(k),h(k,0,0,0),'marked')
  for j in range(s+1):
   for d in range(r+1):
    for f in range(2):
     le(comb(r,d)*M(k),h(r,j,d,f),'forced faces')
  Y=Linear()
  for d in range(4):
   for f in range(2):
    if i+d+f>3:continue
    v=h(k,i,d,f)
    if i==0 and 'n' in mode:v-=h(k,1,d,f)
    z=x('cap',k,d,f)
    le(z,v,'basis cap')
    le(z,comb(k,d)*(q-1)**f*M(k),'mark cap')
    Y+=z
  le(C(k),(1+i)*Y,'crit')
 return rows
if __name__=='__main__':
 for m in ['','h','hn','g','hg','hng']:
  rows=system0(mode=m)
  lp=prep(rows);r=lp.solve(dual=1);print(m,len(rows),r.status)
  if r.success:
   pp=exact(lp,r.x);print(len(pp))
   from collections import Counter
   print(Counter(lp.names[i][0] for i,w in pp))

