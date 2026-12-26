from stack import *
def readbase(label='0an'):
 G,K,C,Q,U=json.load(open(label if '.' in label else 'clus-good-'+label+'.json')); return Piece(list(map(tuple,G)),list(map(tuple,K)),set(map(tuple,C)),list(map(set,Q)),list(map(set,U)))
def paths(G):
 slots=defaultdict(list)
 for i,(u,v) in enumerate(G):
  slots[u].append((i,v));slots[v].append((i,u))
 def extend(u,used,s):
  if s and s<=s[::-1]:yield s
  for i,v in slots[u]:
   if v not in used:yield from extend(v,used|{v},s+(i,))
 for u in slots:yield from extend(u,{u},())
def maskset(data):
 return sum(1<<t for t in data)
def precompute(p,only=False):
 D=Counter((e,f) for e,f,z in p.C);bad={v for v in D if D[v]==1}
 G=list(paths(p.G));K=list(paths(p.K))
 m={(e,f):1<<i for i,(e,f)in enumerate(sorted(bad))}
 allowed=[maskset([f for f in range(len(p.K))if (e,f)in D])for e in range(len(p.G))]
 subsets=defaultdict(list)
 for t in K:subsets[maskset(t)].append(t)
 b=dict()
 for s in G:
  a=allowed[s[0]]
  for e in s[1:]:a&=allowed[e]
  c=a
  while c:
   if c in subsets:
    t=subsets[c][0];cost=len(s)+len(t)+2
    z=sum(m.get((e,f),0)for e,f in product(s,t))
    if z and (z not in b or b[z][0]>cost):b[z]=(cost,s,t)
   c=(c-1)&a
 return b,bad
def get_cover(p,d=0,time=4,perturb=0,verbose=True):
 from scipy.optimize import milp,Bounds,LinearConstraint
 import numpy as np
 import warnings
 warnings.filterwarnings('ignore',message='Unrecognized options detected.*')
 b,bad=precompute(p)
 choices=list(b)
 A=np.array([[(z>>j)&1 for z in choices] for j in range(len(bad))],dtype=np.float64)
 c=np.array([b[z][0]+d+perturb*random.random()for z in choices])
 res=milp(c,integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(A,lb=1),options={"threads":1,"time_limit":time})
 T=[b[z][1:] for z,v in zip(choices,res.x)if v>.5]
 if verbose:print('rects',len(choices),'result',res.fun,res.mip_gap,len(T),[sum(len(r[i])+1 for r in T)+1 for i in [0,1]],flush=True)
 assert not bad-set().union(*(set(product(*r))for r in T))
 return T
def sbvertices(G,s):
 u,v=G[s[0]]
 if len(s)>1 and u in G[s[1]]:u,v=v,u
 h=[u,v]
 for e in s[1:]:
  assert h[-1] in G[e]
  h.append(sum(G[e])-h[-1])
 assert len(set(h))==len(h)
 return h
def makepath(G,segments,labels,m):
 # normalized owner of edge; coordinates vertex block shift relative to owner
 def edge(t,v):return None if v==None else(v[0],(v[1]+t)%m)
 indices=[((a,0),(b,0))for a,b in G]
 path=[];prev=None;nv=set()
 for s,l in zip(segments,labels):
  h=sbvertices(G,s);vl=[(a,l)for a in h]
  assert not nv.intersection(vl) and l!=0
  nv.update(vl)
  path.append((len(indices),0));indices.append((prev,vl[0]))
  path.extend((e,l)for e in s);prev=vl[-1]
 path.append((len(indices),0));indices.append((prev,(0,0)))
 return indices,path
def compact(p,T,labels,m):
 G,S=makepath(p.G,[a for a,b in T],labels,m)
 K,L=makepath(p.K,[b for a,b in T],labels,m)
 C=[((e,0),(f,0),z)for e,f,z in p.C]
 for z,(Y,V) in enumerate(zip(p.Q,p.U)):
  C.extend((e,(f,0),z)for e in S for f in V)
  C.extend(((e,0),f,z)for e in Y for f in L)
  C.extend((e,f,z)for e in S for f in L)
 return G,K,C
def vshift(w,g,m):return None if w==None else(w[0],(w[1]+g)%m)
def folding(G,K,C,m,hist=False):
 # each k occurrence is at color owner 0
 W=Counter((e,f,(b-a)%m)for (e,a),(f,b),z in C)
 def key(p):
  e,f,s=p
  for x in G[e]:yield 0,f,vshift(x,-s,m)
  for y in K[f]:yield 1,e,vshift(y,s,m)
 if hist:core,h=r.strip(W,key)
 else:
  from collections import deque
  freq=defaultdict(set)
  for t in W:
   for b in key(t):freq[b].add(t)
  q=deque(next(iter(u))for u in freq.values()if len(u)==1)
  core=set(W);h=[]
  while q:
   t=q.pop()
   if t in core:
    core.remove(t)
    for k in key(t):
     u=freq[k];u.remove(t)
     if len(u)==1:q.append(next(iter(u)))
 return core,h,Counter(W.values())
if __name__=="__main__":
 p=readbase()
 for w in [0,3,-1]:
  T=get_cover(p,d=w)
  print(T[:5])
  for m in [len(T)+1,2*len(T)+5,3*len(T),6*len(T)]:
   labels=random.sample(range(1,m),len(T))
   H=compact(p,T,labels,m)
   C,h,n=folding(*H,m)
   print(m,n,len(C),len(H[-1]),16*m*len(H[-1]),flush=True)

