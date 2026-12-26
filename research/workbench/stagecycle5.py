from stageflow import *
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
def states(allowconstant=False):
 S=range(64)
 for r,l in product(S,repeat=2):
  if r&l:continue
  f=(63^r)^l
  if (f.bit_count()>2 and not allowconstant) or not center(decode(f)):continue
  req=sum(1<<(5-i)for i in decode(f))
  yield (r,l,f),req
def graph(allowconstant=False,strict=False,contract=1):
 S=dict(states(allowconstant))
 C=[(t,u)for t,req in S.items()for u in range(64)if (req&u)==req and not u&t[2]and (not strict or u==63^t[2])]
 At=Counter(t[2].bit_count()for t,u in C)
 print("states",len(S),len(C),At,flush=True)
 def forbid(z):
  k=center(decode(z))
  return sum(1<<i for i,t in enumerate(T)if not k.intersection(t))
 forbidlist=np.array(list(map(forbid,range(64))),dtype=int)
 R,L,G,Y=np.array([list(u)+[y]for u,y in C]).T
 A=[];empty=forbidlist==63
 for i,((r,l,F),x) in enumerate(C):
  ok=((l&R)==0)&((x&~Y&forbidlist[R])==0)&((Y&~x&forbidlist[l])==0)
  ok&=(~empty[R] | ((G&~F)==0))&(~empty[l]|((F&~G)==0))
  if contract:ok&=~(empty[l]&empty[R])
  if contract==2:ok&=~((empty[l]|empty[R])&(F==G))
  if contract==3:ok&=((F!=G)|~(empty[l]|empty[R]))&~((empty[l]|empty[R])&(F!=G))
  A.append(np.where(ok)[0])
 ptr=np.cumsum([0]+[len(a)for a in A]);idx=np.concatenate(A)
 W=csr_matrix((np.ones(len(idx),dtype=np.int8),idx,ptr),shape=(len(C),)*2)
 _,comp=connected_components(W,directed=True,connection="strong")
 verts={}
 for v,a in enumerate(comp):verts.setdefault(a,[]).append(v)
 print(len(verts),Counter(len(B) for B in verts.values()),flush=True)
 possible=[B for B in verts.values()if len(set().union(*(decode(C[v][0][2])for v in B)))==6]
 if possible:
  B=max(possible,key=len);print("poss",len(possible),len(B))
  for v in B[:6]:print(C[v],len(A[v]))
 return C,A,list(verts.values())
if __name__=="__main__":
 for a,s,k in [(False,True,1),(False,False,1),(False,False,2)]:
  C,A,P=graph(a,s,k)

