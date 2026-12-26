import sys
from functools import lru_cache
sk=[[] for i in range(11)]
for l in open('layer-profs.txt'):
 j,t,n,a,b,m=map(int,l.split()); d=n-a-b; p=a+2*b+4*d; sk[j].append((p,n,a,b,t,m))
def firstok(j,t,n):return max((p for p,x,a,b,r,m in sk[j] if x<=n and r<=t),default=-1)
@lru_cache(None)
def maxP(w,t,n):
 return max([0]+[p+maxP(w-j,t-r,n) for j in range(1,min(10,w)+1) for p,x,a,b,r,m in sk[j] if x<=n and r<=t])
for t in range(3,11):
 n=min(int(l.split()[2]) for l in open('orbitall.txt') if int(l.split()[0])==t and int(l.split()[-1])==10)
 for w in [min(35-4*t,16),11,9,7]:
  if w<=0:continue
  ok=[]
  for j in range(1,min(10,w)+1):
   for p,x,a,b,r,m in sk[j]:
    if n<x or t<r:continue
    residual=maxP(w-j,t-r,n)
    if (4*n-p>residual or 4*(n-x)+2*a+b>residual or (w-j)*4<2*a+b or w-j < (3 if a else 1 if b else 0)):continue
    ok.append((j,p,x,a,b,r,m))
  print('tau',t,'n',n,'w',w,'p',maxP(w,t,n),'eligible',len(ok),'j',sorted(set(v[0] for v in ok)),'best',max(ok,default='-'))
