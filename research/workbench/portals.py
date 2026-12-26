from arbsparse import Sat
from rooted import Graph,Pair,graph_from
from itertools import product,combinations,permutations
import sys,time,random
def paths(G,s=0,t=1):
 def f(v=0,u=set(),p=()):
  if v==t:yield p;return
  for i in G.N[v]:
   a,b=G.E[i];w=a+b-v
   if w not in u:yield from f(w,u|{v},p+(i,))
 return list(f(s))
def find(g,b=None,mode="",time1=12):
 t0=time.time()
 if b is None:b=g
 G=graph_from(g);H=graph_from(b);Q=Pair(G,H)
 P=paths(G);R=paths(H)
 s=Sat();W={p:s.var(True) for p in Q.ids};s.add(*W.values())
 if 'd'in mode:
  P=[p for p in P if len(p)<=4];R=[p for p in R if len(p)<=4]
 if 's'in mode and g==b:
  for i,j in W:s.add(-W[i,j],W[j,i])
 F={k:[]for k in W}
 J={}
 for k,p in enumerate(P):
  for l,r in enumerate(R):
   u=s.var(True);J[k,l]=u
   for z in product(p,r):
    F[z].append(u);s.add(-u,W[z])
 for p in W:s.add(-W[p],*F[p])
 for p,L in Q.weak:s.add(-W[p],*(W[x]for x in L))
 for i in G.ids:s.add(*(W[i,j]for j in H.ids))
 for i in H.ids:s.add(*(W[j,i]for j in G.ids))
 if 'a'in mode and g.startswith('k'):
  # order equivalent internal nodes
  for x in range(3,G.n):
   u=G.E.index((1,x-1));v=G.E.index((1,x))
   s.add(W[u,0],-W[v,0])
 for j in range(15000):
  if s.solve(7000)!=10:break
  A={x for x,c in W.items() if c in s.v}
  assert Q.peel(A,True)==A
  C=Q.peel(A)
  if not C:
   print("success",g,b,mode,len(A),j,s.elapsed(),sorted(A),flush=True)
   print("allowed paths",[(P[i],R[j])for (i,j),v in J.items()if v in s.v],flush=True)
   return A
  for k in range(3):s.add(*(-W[x]for x in Q.minimal(C)))
  if time.time()-t0>time1:break
 print(g,b,mode,len(P),len(R),s.status,j,s.elapsed(),flush=True)
if __name__=="__main__":
 for g in sys.argv[2:]:
  if find(g,mode=sys.argv[1]):break
