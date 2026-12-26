from quicksolver import *
def local(n,m,k,lim=15000):
 s=Sat()
 T={w:s.var(True) for w in product(range(n),range(m),range(k))}
 s.add(T[0,0,0])
 A=maskaxes(T)
 for w,v in T.items():
  if any(w[:2]):
   for N in A[w]:s.add(-v,*N)
  else:
   for j,l in combinations(range(3),2):s.add(-v,*A[w][j],*A[w][l])
 # if D missing at(0,0), require only one such triple
 forbid_box(s,T)
 for i in range(6000):
  if s.solve(lim)!=10:
   print(n,m,k,'failure',s.status,i,s.elapsed(),flush=True)
   return
  H={w for w,t in T.items()if t in s.v}
  c=construct.peel(H)
  if not c:
   print(n,m,k,'found',len(H),i,s.elapsed(),sorted(H),flush=True)
   return H
  for u in range(3):
   d=mini(c,1);s.add(*(-T[w]for w in d))
if __name__=="__main__":
 for n,m,k in [(3,3,3),(3,3,4),(3,4,3),(4,4,3),(4,4,4),(4,5,4),(5,5,4),(5,5,5),(6,6,6),(5,7,5)]:
  if local(n,m,k):break

