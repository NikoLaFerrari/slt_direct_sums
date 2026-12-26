from vall import *
from maskfind import Search
def code(n,z=2):
 T=pi.expanded(n,z)
 B=lambda w:tuple(a for a,f in w)
 C=[{a:j for j,a in enumerate(sorted(set(c)))}for c in zip(*T)]
 U={w:tuple(c[x]for c,x in zip(C,w))for w in T}
 return set(U.values()),{B(w):r for w,r in U.items()if all(not any(y)for a,y in w)}
def start(single=True):
 n=164
 T,key=code(n)
 R=pi.seed(n)
 print(len(T),flush=True)
 for w in ['01112','02112']:
  v=tuple(map(int,w))
  for H,k in [(R,v),(T,key[v])]:
   E=Search(H,[(k,2)])
   M=E.solve(1000)
   if M:print(M,flush=True)
if __name__=="__main__":start()
