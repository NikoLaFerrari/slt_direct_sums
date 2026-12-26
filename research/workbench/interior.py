from mincore import *
import glob
def pieces():
 for p in sorted(glob.glob('rank2-*.json')):
  R=set(map(tuple,json.load(open(p))))
  for sa,sb in combinations(range(4),2):
   for xy in sorted({(w[sa],w[sb]) for w in R}):
    V=[w for w in R if (w[sa],w[sb])==xy]
    if len(V)!=2:continue
    a,b=V
    z=next(i for i in range(4) if a[i]!=b[i])
    w=6-sa-sb-z
    for A,B in [(sa,sb),(sb,sa)]:
     def lab(v):
      return (0 if v[A]==a[A]else v[A]+10,0 if v[B]==a[B] else v[B]+10,0 if v[z]==a[z] else 1 if v[z]==b[z]else v[z]+10,0 if v[w]==a[w]else v[w]+10)
     yield p,tuple([A,B,z,w]),a,sorted(lab(t) for t in R)
def rotor(R,q=2):
 T=set()
 for j in range(q):
  for k in range(2):
   for x,y,z,w in R:
    off=100*(1+2*j+k)
    x=x+off if x else x;y=y+off if y else y
    z=z+off if z>1 else (j+z)%q;w=w+off if w else (j+k)%q
    if k==1:z,w=w,z
    T.add((x,y,z,w))
 return T
def test():
 best=1e6
 for p,order,a,T in pieces():
  V=rotor(T)
  C=[len(c)for k,c in construct.projections(V,3)]
  if sum(C)<best:
   print(p,order,a,len(T),len(V),C,flush=True)
   best=sum(C)
  if not C:
   print('success',construct.dimension(V),construct.active_counts(list(V)))
   S={w for w in V if w[:2]==(0,0)}
   print('root',S)
   D=maskaxes({w:w for w in V})
   assert all(all(D[w])for w in S)
   Path('rotor.json').write_text(json.dumps(sorted(V)));break
if __name__=="__main__":test()
