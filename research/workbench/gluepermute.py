from masktoggle import *
from itertools import permutations
def attach(H,p,K,q,axis,extras=[]):
 C=list(map(set,zip(*H)));c=tuple(max(a)+1 for a in C)
 w,i=p;v,j=q
 assert axis[i]==j
 V=[]
 for a,r in enumerate(axis):
  g={0:0}if a<2 else {}
  if a!=i:
   if v[r] in g and g[v[r]]!=w[a] or v[r]not in g and w[a]in g.values():return
   g[v[r]]=w[a]
  if extras:g.update(extras[a])
  V.append(g)
 def rename(u):
  return tuple(V[a].get(u[r],c[a]+u[r])for a,r in enumerate(axis))
 return H|{rename(u)for u in K}
def axes():
 for u in [(0,1),(1,0)]:
  for v in permutations(range(2,5)):yield u+v
def stats(H):
 print(len(H),len(list(ports(H))),sizes(H))
def look(H):
 S=list(ports(H));cnt=0
 for p,q in product(S,S):
  if p[1]>=2:continue
  for axis in axes():
   if axis[p[1]]!=q[1]:continue
   T=attach(H,p,H,q,axis)
   if not T:continue
   l=list(ports(T))
   if not any(t for a,t in sizes(T).values()):
    F=projtest(T,l)
    print("ok",p,q,axis,len(T),len(l),list(t for a,t in F.values()))
    if not any(t for a,t in F.values()):
     print("SUCCESS")
     Path("joinperm.json").write_text(json.dumps(sorted(T)));return
    cnt+=1
 print("count",cnt)
if __name__=="__main__":
 for p in sys.argv[1:]:
  H=decode(Path(p).read_text().splitlines()[-1])
  look(H)
