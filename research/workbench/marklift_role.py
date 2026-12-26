from landing import *
from functools import lru_cache
import random,time
ABC=0,1,4
UV=2,3
def mix(w,m):
    x,y,a,b,z=w;i,j,k=m
    return ((x,i),(y,j),a,b,(z,k))
def demix(t):
    (x,i),(y,j),a,b,(z,k)=t
    return (x,y,a,b,z),(i,j,k)
def masks(w,m):
    return sum(1<<j for j in ABC)+4*(int(1 in m)+2*int(2 in m))
def flags(n,w,S):
   return pi.flags(n,S,w)
def digits(w):return ''.join(map(str,w))
def guard(w,m):return True
def marks(n,guard=guard,values=(3,3,1),same=True,tagonly=False,F=None,q=1):
 if F is None:F=base(n,q)[0]
 mm=list(product(*(range(v)for v in values)))
 E={w:flags(n,w,range(5))if q==1 and n else set() for w in F}
 A={mix(w,m):masks(w,m)&~sum(1<<j for j in E[w]) for w in F for m in mm if guard(w,m)}
 B={t:demix(t)for t in A}
 H=set(A)
 hist=[]
 while H:
  exc=set()
  for i in [2,3,0,1,4]:
   norm={}
   for t in H:
    z=omit(t,i)
    letter=(B[t][0][i] if same else t[i])
    if z not in norm:norm[z]=letter
    elif norm[z]!=letter:norm[z]=None
   exc.update(t for t in H if A[t]>>i&1 and norm[omit(t,i)] is not None)
  if not exc:break
  H-=exc
  hist.append(len(H))
 return H,{v:B[v]for v in H},hist
def test(n,values=(3,3,1)):
 Q=lambda w,m:(m[0]or not w[0])and (m[1]or not w[1])
 for f in [guard,lambda w,m:any(m),Q,lambda w,m:(sum(t>0 for t in m)>=2)]:
  T,B,h=marks(n,f,values)
  print(n,values,len(T),len({w for w,m in B.values()}),len(h),sorted(Counter(m for w,m in B.values()).items()))
  if f==guard:
   U=defaultdict(set)
   for w,m in B.values():U[w].add(m)
   print('hist',Counter(max(sum(int(t>0)for t in m)for m in M)for M in U.values()),'never',list(map(digits,sorted(w for w,M in U.items()if len(M)==1)))[:20])
if __name__=="__main__":
 for n in [156,164]:
  for values in [(3,3,1),(3,3,3)]:test(n,values)

