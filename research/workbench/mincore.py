from seedio import *
def kcore(V,m):
 X=set(V)
 while X:
  n=len(X)
  L=[Counter(w[:i]+w[i+1:] for w in X)for i in range(len(next(iter(X))))]
  X={w for w in X if sum(t[w[:i]+w[i+1:]]>=2 for i,t in enumerate(L))>=m}
  if n==len(X):break
 return X
def isolate(X,n):
 for w in sorted(X):
  V=kcore(X-{w},n)
  if V:return w,V
if __name__=="__main__":
 L=Path('common.jsonl').read_text().splitlines()
 best=[0,None]
 for t in Path("raretables").read_text().splitlines():
  k=int(t.split()[0]);V=decode(json.loads(L[k-1]))
  X=kcore(V,4)
  if len(X)>best[0]:best=[len(X),k];print(*best,len(V),flush=True)
  if X:
   U=isolate(X,4)
   if U:
    print('nonminimal',k,len(X),len(U[1]));break
