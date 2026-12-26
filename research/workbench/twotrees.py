from quicksolver import *
def local(n,m,k,lim=15000,two=2):
 s=Sat()
 T={(i,a+(n-1)*i if a else 0,b+(m-1)*i if b else 0,c):s.var(True) for i,a,b,c in product(range(two),range(n),range(m),range(k))}
 s.add(T[0,0,0,0]);s.add(T[1,0,0,0])
 mindegree(s,T,3)
 P=table(s,T,(1,2,3))
 # allow starting only at (0,0,*)
 forbid_box(s,P)
 for i in range(5000):
  if s.solve(lim)!=10:
   print(n,m,k,'failure',s.status,i,s.elapsed(),flush=True)
   return
  H={w for w,t in T.items()if t in s.v}
  c=construct.peel({w[1:]for w in H})
  if not c:
   print(n,m,k,'found',len(H),i,s.elapsed(),sorted(H),flush=True)
   print(construct.dimension(H),construct.active_counts(list(H)),flush=True)
   return H
  for u in range(4):
   d=mini(c,1);s.add(*(-P[w]for w in d))
if __name__=="__main__":
 for n,m,k in [(3,3,3),(3,3,4),(3,4,3),(4,4,3),(4,4,4),(4,5,4),(5,5,4)]:
  if local(n,m,k):break

