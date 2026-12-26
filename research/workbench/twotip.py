from quicksolver import *
def local(n,m,k,lim=15000):
 s=Sat()
 T={w:s.var(True) for w in product(range(n),range(m),range(k))if not(w[0]==w[1]==0 or w[0]==0 and w[2]==1 or w[1]==0 and w[2]==0)}
 s.add(T[0,1,0]);s.add(T[1,0,1])
 A=maskaxes(T)
 for w,v in T.items():
  if w!=(1,0,1):
   for N in A[w]:s.add(-v,*N)
  else:
   for j in (1,2):s.add(-v,*A[w][j])
   for v1 in A[w][0]:s.add(-v1)
 forbid_box(s,T)
 for i in range(1200):
  if s.solve(lim)!=10:
   print(n,m,k,'failure',s.status,i,s.elapsed(),flush=True)
   return
  H={w for w,t in T.items()if t in s.v}
  c=construct.peel(H)
  if not c:
   print(n,m,k,'found',len(H),i,s.elapsed(),sorted(H),flush=True)
   return H
  for u in range(2):
   d=mini(c,1);s.add(*(-T[w]for w in d))
if __name__=="__main__":
 for n,m,k in [(3,3,4),(3,4,4),(4,3,4),(4,4,4),(3,4,5),(5,5,4)]:
  if local(n,m,k):break

