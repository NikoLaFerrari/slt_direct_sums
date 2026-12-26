from maskfind import *
def bounded(H,P,k,zero={0,1},hint="tight"):
 m=len(next(iter(H)))
 s=Search(H,[],zero=zero)
 sat=s.s
 s.P=P
 s.D=[{(i,x):sat.var(True) for i,c in enumerate(s.c) for x in c}for _ in range(k)]
 for g in s.D:
  for i in zero:sat.add(-g[i,0])
  for v in g.values():sat.phase(v if hint=="tight"else -v)
 for t,(w,i) in enumerate(P):
  choices=[]
  for g in s.D[:min(t+1,k)]:
   l=sat.var()
   for j,x in enumerate(w):sat.add(-l,g[j,x]if j==i else -g[j,x])
   choices.append(l)
  sat.add(*choices)
 for J,T,ids,A,V in s.T:
  for w,B in V.items():
   for g in s.D:
    v=[g[j,x]for j,x in zip(J,w)]
    for i,z in enumerate(v):sat.add(-z,B[i],*v[:i],*v[i+1:])
 return s
def optimise(H,k=3,m=6,mode=0,fn='fastglue'):
 P=sorted(ports(H,mode))
 for i in range(k,m+1):
  s=bounded(H,P,i)
  G=s.solve(180)
  if G:
   T=compress(expand(H,G));print(G,flush=True);verify(T)
   Path(fn+'.data').write_text(repr([sorted(H),P,G]))
   return H,G
if __name__=="__main__":
 random.seed(779);optimise(initial(),1,4)
