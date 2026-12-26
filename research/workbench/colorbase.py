from quicksolver import *
def local(n,anchor=0):
 s=Sat()
 V={w:s.var(True) for w in product(range(2),repeat=n) if 2<=sum(w)<=n-2}
 s.add(*V.values())
 D=maskaxes(V)
 for w,x in V.items():
  A=sum(D[w],())
  c=Counter(w);B=sum(v==2 for v in c.values())
  m=4-2*B
  for P in combinations(A,len(A)-m+1):s.add(-x,*P)
  for P in combinations(A,5):s.add(-x,*(-t for t in P))
 s.add(V[(0,)*anchor+(1,)*(n-anchor)])
 for P in combinations(range(n),3):
  T=table(s,V,P)
  if all(u in T for u in product(range(2),repeat=3) if len(set(u))>1):
   s.add(*(-t for u,t in T.items() if len(set(u))>1))
 print('start',n,anchor,len(V),s.m)
 if s.solve()==10:
  W=[w for w,x in V.items() if x in s.v]
  print("found",len(W),construct.active_counts(W),Counter(map(sum,W)))
  return W
 else:print("end",s.status)
if __name__=="__main__":
 for n in range(5,9):
  for j in range(2,n//2+1):local(n,j)

