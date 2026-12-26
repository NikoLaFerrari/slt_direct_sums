from cluster import *
from dataclasses import dataclass
@dataclass
class Piece:
 G:list
 K:list
 C:set
 Q:list
 U:list
 def status(self,verbose=True):
  W=Counter((e,f)for e,f,z in self.C)
  if verbose:print('Piece sizes',len(self.G),len(self.K),len(self.C),len(W),len(self.Q),Counter(W.values()),flush=True)
  grid,h=r.grid(self.G,self.K,W)
  if verbose:print('Grid',h[:20],len(h),'left',len(grid),flush=True)
  for G,rich,pairs in [(self.G,self.Q,{(e,z)for e,f,z in self.C}),(self.K,self.U,{(f,z)for e,f,z in self.C})]:
   q=r.palette(G,pairs)[0]
   if verbose:print('remaining after palette',len(q),'cover',Counter(Counter(e for a in rich for e in a).values()),flush=True)
   assert not q
  for z,(v,w) in enumerate(zip(self.Q,self.U)):
   S={(e,f)for e,f,c in self.C if c==z}
   g=Graph(self.G);k=Graph(self.K)
   assert v==g.core(v,True) and w==k.core(w,True)
   assert all(any((e,f)in S for f in k.N[0]) for e in v)
   assert all(any((e,f)in S for e in g.N[0]) for f in w)
   assert S==r.grid(self.G,self.K,S,{0},{0})[0]
   for e,f in S:
    if f not in w and 0 in self.G[e]:assert sum((i,f)in S for i in g.N[0])>=2
    if e not in v and 0 in self.K[f]:assert sum((e,i)in S for i in k.N[0])>=2
  return grid
def pairseed(R=r.R,D=r.D,E=r.FOUR):
 n=len(E);m=max(chain(*E))
 G=[tuple(x+m*z if x else 0 for x in edge)for z in [0,1]for edge in E]
 C={(i+n*z,j+n*z,z)for z in [0,1]for i,j in R}
 Q=[{i+n*z for i in D}for z in [0,1]]
 return Piece(G,G,C,Q,Q)
def stages(p,arr,outgoing,sz,gap=1):
 d=len(arr)
 L=d+(d+1)*gap
 def gluer(G,side):
  nv=max(chain(*G))+1;m=len(G)
  gl=[(1+nv*i+a,1+nv*i+b)for i in range(sz)for a,b in G]
  roots=[[0]+[None]*(L-1)+[1+nv*i] for i in range(sz)]
  paths=[[None]*L for i in range(sz)]
  fresh=1+nv*sz
  for i in range(sz):
   for j,a in enumerate(arr):
    e=m*i+a[side]
    b=outgoing(i,j)
    t=gap+(gap+1)*j
    assert paths[b][t]==None
    paths[b][t]=e
    roots[b][t:t+2]=gl[e]
  for k in range(sz):
   rr=roots[k]
   for i,x in enumerate(rr):
    if x==None:rr[i]=fresh;fresh+=1
   assert len(set(rr))==len(rr)
   for i,v in enumerate(paths[k]):
    if v==None:
     paths[k][i]=len(gl)
     gl.append((rr[i],rr[i+1]))
  return gl,paths
 G,S=gluer(p.G,0)
 K,T=gluer(p.K,1)
 C=set();Q=[];U=[]
 for i in range(sz):
  a,b,q=len(p.G)*i,len(p.K)*i,len(p.Q)*i
  C.update((e+a,f+b,z+q)for e,f,z in p.C)
  for z,(v,w) in enumerate(zip(p.Q,p.U)):
   E={e+a for e in v};F={f+b for f in w}
   C.update((e,f,z+q)for e in S[i] for f in F)
   C.update((e,f,z+q)for e in E for f in T[i])
   C.update((e,f,z+q)for e in S[i] for f in T[i])
   Q.append(set(S[i])|E);U.append(set(T[i])|F)
 return Piece(G,K,C,Q,U)
def form1():
 p=pairseed()
 a=[(6*z+i,6*z+j) for z in range(2) for i,j in [(0,5),(5,0),(2,2),(3,3)]]
 n=len(a)
 return stages(p,a,lambda i,j:(i+n)//n%3*n+(i+j)%n,3*n)
if __name__=="__main__":
 p=pairseed()
 assert not p.status()
 q=form1()
 c=q.status()
 print('remaining',sorted(c)[:20])

