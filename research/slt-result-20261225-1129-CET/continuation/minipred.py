from functools import lru_cache as memo
from itertools import product
import sys
@memo(None)
def options(d):
 n=len(d)
 for bits in ():pass
 opts=[]
 for q in product([0,1],repeat=n+1):
    if any(v==0 and q[i]!=q[i+1]for i,v in enumerate(d)):continue
    def step(t):
        s=[int(a==t and(not t or i==0 or d[i-1])) for i,a in enumerate(q)]
        return s[n],tuple(d[i]+s[i]-s[i+1]for i in range(n))
    opts.append((q,step(0),step(1)))
 return opts
@memo(None)
def F(t,d):
 if t==0:return 0
 if sum(d)>t:
    for j in range(len(d),-1,-1):
        if sum(d[j:])>=t:return F(t,d[j+1:]) if d[j]>=t else solve(t,d)[0]
 return solve(t,d)[0]
def solve(t,d):
 return min((max(u+F(t-1,s),v+F(t-1,z)),q,s,z)for q,(u,s),(v,z) in options(d))
if __name__=="__main__":
 for k in range(1,int(sys.argv[1])+1):
  print(k,flush=True)
  d=(0,)*k
  for t in range(1,int(sys.argv[2])+1):
    v=F(t,d)
    if t<15 or t%10==0 or F(t-1,d)==v and (t==1 or F(t-2,d)==v):print(t,v,t-2*v,solve(t,d)[1],F.cache_info().currsize,flush=True)

