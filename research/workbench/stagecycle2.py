from stageflow import *
from functools import lru_cache
def states(allowconstant=False):
 S=[z for z in range(64)if center(decode(z))]
 for r,l in product(S,repeat=2):
  if r&l:continue
  f=(63^r)^l
  if (f.bit_count()>2 and not allowconstant) or not center(decode(f)):continue
  req=sum(1<<(5-i)for i in decode(f))
  yield (r,l,f),req
def graph(allowconstant=False,strict=False):
 S=dict(states(allowconstant))
 C=[(t,u)for t,req in S.items()for u in range(64)if (req&u)==req and not u&t[2]and (not strict or u==63^t[2])]
 At=Counter(t[2].bit_count()for t,u in C)
 print("states",len(S),len(C),At,flush=True)
 edges=[[]for _ in C]
 def forbid(z):
  k=center(decode(z))
  return sum(1<<i for i,t in enumerate(T)if not k.intersection(t))
 forbidlist=list(map(forbid,range(64)))
 for i,((r,l,F),x) in enumerate(C):
  for j,((R,L,G),y)in enumerate(C):
   if l&R:continue
   if x&~y&forbidlist[R]or y&~x&forbidlist[l]:continue
   edges[i].append(j)
 return C,edges
def comps(C,A):
 import sys;sys.setrecursionlimit(100000)
 from scipy.sparse import csr_matrix
 from scipy.sparse.csgraph import connected_components
 R=csr_matrix(([1]*sum(map(len,A)),tuple(zip(*((v,w)for v,K in enumerate(A)for w in K)))),shape=(len(C),)*2)
 _,W=connected_components(R,directed=True,connection="strong")
 verts={}
 for v,a in enumerate(W):verts.setdefault(a,[]).append(v)
 print(len(verts),Counter(len(B) for B in verts.values()),flush=True)
 possible=[B for B in verts.values()if len(set().union(*(decode(C[v][0][2])for v in B)))==6]
 if possible:
  B=max(possible,key=len);print("poss",len(possible),len(B))
  for v in B[:6]:print(C[v],len(A[v]))
 return possible
if __name__=="__main__":
 for a,s in [(False,True),(False,False),(True,False)]:
  C,A=graph(a,s);comps(C,A)

