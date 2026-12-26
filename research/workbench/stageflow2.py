from stageflow import *
def verify(u,l,r,both=False):
 q,v=u
 if q and set(r)-set(l):
  if not center(set(decode(q))|(set(r)-set(l))):return False
 if v and set(l)-set(r):
  if not center(set(decode(v))|(set(l)-set(r))):return False
 return True
def run(cap=3):
 O=[z for z in options()if sum(x.bit_count()for x in z)>=cap]
 V={u:[(v,decode(63&~(v[1]|u[0])))for v in O
    if not u[0]&v[1] and center(decode(63&~(v[1]|u[0]))) and (u[0]|v[1]).bit_count()>=4]for u in O}
 A={(u,v):F for u in O for v,F in V[u]}
 print(len(O),sum(map(len,V.values())),flush=True)
 edges={k:[(k[1],v)for v,H in V[k[1]]if verify(k[1],F,H)] for k,F in A.items()}
 import sys;sys.setrecursionlimit(100000)
 # get strongly connected
 from scipy.sparse import csr_matrix
 from scipy.sparse.csgraph import connected_components
 import numpy as np
 keys=list(A);ids={v:i for i,v in enumerate(keys)}
 R=csr_matrix(([1]*sum(map(len,edges.values())),tuple(zip(*((ids[v],ids[w])for v in keys for w in edges[v])))),shape=(len(keys),)*2)
 _,W=connected_components(R,directed=True,connection="strong")
 verts={}
 for v,a in zip(keys,W):verts.setdefault(a,[]).append(v)
 print(len(verts),Counter(len(B) for B in verts.values()),flush=True)
 possible=[B for B in verts.values()if len(set().union(*(A[v]for v in B)))==6]
 if possible:
  B=max(possible,key=len);print("poss",len(possible),len(B))
  for v in B[:6]:print(v,A[v],len(edges[v]))
 return keys,A,edges,possible
if __name__=="__main__":run()

