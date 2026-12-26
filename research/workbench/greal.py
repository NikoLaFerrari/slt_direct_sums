from arbsparse import *
from gdirect import *
def search(n,tmax=800,seed=10,efficient=True,outdir=''):
 r=random.Random(seed)
 U=list(product(range(n),repeat=3))
 A=(0,0,0);B=(1,0,0);s=Sat()
 r.shuffle(U)
 V={w:s.var(True) for w in U}
 N=maskaxes(V)
 for w,v in V.items():
  if w in [A,B]:s.add(v)
  if w[1:]==(0,0)and w[0]>2:s.add(-v)
  for L in N[w]:
   for w0 in [A,B]:
    if w!=w0:s.add(-v,*(t for t in L if t!=V[w0]))
   if efficient:
    for choice in combinations(L,3):s.add(-v,*(-t for t in choice))
 best=None
 for i in range(tmax):
  if s.solve(40000)!=10:break
  W=[w for w in U if V[w]in s.v]
  C=set(W)-{A,B};MC=set(map(tri,C));T={w:tri(w)for w in W}
  G=graph(T.values());D=flat(T.values())
  X=ports(list(T.values()))
  con=connex(MC,G)
  cut=sum(len(E)==3 and E<=MC for E in D.values())
  null=len(W)-rank(T.values())
  if not null and X and con and cut:
   x=sorted(C)
   if best is None or len(x)<len(best):
    print(n,i,len(x),len(X),cut,''.join(''.join(map(str,w))+' 'for w in x),flush=True)
    best=x
    Path(f'{outdir}gdirect-{n}-{seed}.json').write_text(json.dumps(x))
   if len(x)<=18:break
  L=construct.peel(C)
  if not L:L=C
  s.add(*(-V[w]for w in L))
 print('end',n,i,len(best)if best else None,flush=True)
if __name__=="__main__":
 for n in [3,4,5]:search(n,2000,n*1210)
