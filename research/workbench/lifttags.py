from mincore import *
def closure(V):
 L=maskaxes(dict((v,v)for v in V))
 A={v:sum(bool(x)for x in r)for v,r in L.items()}
 T={v for v in V if A[v]==4}
 def expand(t):
    t=set(t)
    while True:
     x=set(t)
     for v in t:
      if v in T:
       x.update(w[0]for w in L[v] if len(w)==1)
     if x==t:return t
     t=x
 z=max((expand([v])for v in T),key=len)
 return len(T),len(z),construct.dimension(z)
def ext(V,n,limit=120,depth=20000,verbose=True):
 M=Sat()
 X={w+(i,):M.var(True) for w in sorted(V) for i in range(n)}
 for e in X.values():M.phase(-e)
 w=next(w for w in V if any(x[0]==w for x in [])) if False else None
 D=maskaxes({w:w for w in V});x=next(w for w in V if sum(bool(t) for t in D[w])==4)
 M.add(X[x+(0,)]);M.add(X[x+(1,)])
 mindegree(M,X,5)
 Ts={S:table(M,X,S) for S in combinations(range(6),4) if 5 in S}
 for t in range(limit):
  if M.solve(depth)!=10:
   if verbose:print('extend',n,M.status,t,M.elapsed(),flush=True)
   M.close()
   return None
  # The most violated pair of C values in a projected triple often suffices.
  witnessed=False
  for i,j in combinations(range(n),2):
   for axes,T in Ts.items():
    R={w[:-1] for w,v in T.items() if w[-1]==i and v in M.v and T[w[:-1]+(j,)] in M.v}
    P=construct.peel(R)
    if P:
     H=mini(P,1)
     M.add(*(-T[w+(k,)] for w in H for k in (i,j)))
     witnessed=True
  if witnessed:continue
  if not cut(M,Ts):
   Y={w for w,s in X.items() if s in M.v};M.close()
   print('success',n,len(Y),construct.dimension(Y),construct.active_counts(list(Y)))
   Path('ext-min5.json').write_text(json.dumps(sorted(Y)));return Y
 M.close()
 if verbose:print('extend',n,'cutoff',limit,M.elapsed(),flush=True)
if __name__=="__main__":
 V=decode(json.loads(open('nodual1105.jsonl').read().splitlines()[-1]))
 print("required",closure(V),flush=True)
 for n in [2,3,4,5,7]:
  if ext(V,n):break
