from quicksolver import *
def masks(w,r):
 return {j for j,x in enumerate(w)if 0<x<=r and w.count(x)==1}
def active(N,w,H,r):
 return masks(w,r)|{i for i,G in enumerate(N[w])if H.intersection(G)}
def peelmark(R,r):
 N=maskaxes({w:w for w in R});d=len(next(iter(R)))
 H=set(R)
 while H:
  C={w for w in H if len(active(N,w,H,r))==d}
  if C==H:break
  H=C
 return H
def trim(R,r):
 R=peelmark(R,r)
 for w in sorted(R):
  if w in R and len(R)>1 and (c:=peelmark(R-{w},r)):R=c
 return R
def configure(s,V,r):
 N=maskaxes(V)
 for w,x in V.items():
  g=masks(w,r)
  assert len(g)==1
  A=[G for i,G in enumerate(N[w]) if i not in g and G]
  for C in combinations(A,max(0,len(A)-(2*r-2)+1)):s.add(-x,*(t for L in C for t in L))
  for C in combinations(A,2*r-1):s.add(-x,*( -s.any(L)for L in C))
  for L in A:
   for j,k in combinations(L,2):s.add(-x,-j,-k)
def model(r,n,grp=None):
 S=Sat();V={}
 for w in product(range(r+1),repeat=n):
  if not all(j in w for j in range(1,r+1))or len(masks(w,r))!=1:continue
  if grp and not grp(w):continue
  V[w]=S.var(True)
 if not V:return
 full=[w for w in V if all(w.count(j)%2 for j in range(1,r+1))]
 if not full:return
 x=next((x for x in full if len(set(j for j in x if j))==r and list(x)==sorted(x)),full[0])
 S.add(V[x])
 configure(S,V,r)
 Ts={P:table(S,V,P) for P in combinations(range(n),r+1)}
 print("start",len(V),len(Ts),S.n,S.m,S.elapsed(),x,flush=True)
 for j in range(1200):
  if S.solve(100000)!=10:print("end",S.status,j,S.elapsed(),flush=True);return
  W=[w for w,x in V.items() if x in S.v]
  bad=[]
  for P,T in Ts.items():
   W0={w for w,x in T.items() if x in S.v}
   C=trim(W0,r)
   if C:
    S.add(*(-T[w]for w in C));bad.append(len(C))
  if not bad:
   print("FOUND",r,n,len(W),S.elapsed(),flush=True)
   Path(f"colors{r}x{n}.json").write_text(json.dumps(W));return W
  if j%10==0:print(j,len(W),len(bad),sum(bad),S.elapsed(),flush=True)
if __name__=="__main__":
 print(model(*map(int,sys.argv[1:])))

