from wshift import *
from arbsparse import sparse
def rank(P):
 A={}
 for r in P:
  w={i for i in enumerate(r)}
  while w:
   z=min(w)
   if z in A:w^=A[z]
   else:A[z]=w;break
 return len(A)
def trim(P):
 T={z:z for z in P};K=rules(T)
 return peel0(T,K,set(P))
def branch(n=5,mode=0,limit=500):
 P=gen(n)
 A=P[0];B=P[1]
 s=Sat()
 V={r:s.var(True) for r in P}
 s.add(V[A]);s.add(V[B])
 D=rules(V)
 for r in P:
  for N in D[r]:
   for w in [A,B]:
    if w!=r:s.add(-V[r],*(t for t in N if t!=V[w]))
 # force the shared line of A and B have degree 3
 for i,j in combinations(range(2,n),2):s.add(-V[P[i]],-V[P[j]])
 if mode:
  # make a second separate line have degree one with two candidate partners in another copy
  pass
 good=0;best=None
 for i in range(limit):
  if s.solve()!=10:break
  T={r for r,z in V.items() if z in s.v}
  if R:=trim(T-{A,B}):s.add(*(-V[r]for r in R));continue
  good+=1
  L=len(T)-rank(T)
  force=[r for r in T if not trim(T-{r})]
  score=L*100+len(T)+int(not force)*100
  if best is None or score<best:
   print('n',n,'i',i,'N',len(T),'nullity',L,'force',len(force),sorted(T),flush=True)
   best=score
  if not L and force:break
  s.add(*(-V[r] for r in T))
 print(n,'iterations',i,'unique',good,flush=True)
if __name__=="__main__":
 for n in range(4,13):branch(n,0,500)
