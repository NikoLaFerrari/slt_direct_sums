from rooted import *
from itertools import permutations
import shared_color as r
def cluster(k=[(2,4,1,5),(2,3,1,5),(0,3,1,4)],tt=[[0,3,2],[0,4,2],[]],d=r.D,order=None):
 G=[];used={};A=[];S=[];Q=[];E=[]
 if order is None:order=[(0,1,2,3)]*len(k)
 for z,(cycle,t) in enumerate(zip(k,tt)):
  def edge(a,b,share=True):
   pair=tuple(sorted((a,b)))
   if share and pair in used:return used[pair]
   if share:used[pair]=len(G)
   G.append(pair);return len(G)-1
  cyc=[cycle[i] for i in order[z]]
  a=[edge(cyc[u],cyc[v],i in d) for i,(u,v) in enumerate(r.FOUR)]
  s=[edge(i,j)for i,j in zip(t,t[1:])]
  A.append(a);S.append(s)
  E.append({a[i]for i in d});Q.append(set(s)|E[-1])
 return G,A,S,Q,E
def join(g,k,perm,R=r.R,skip=0):
 G,A,S,Q,D=g;K,B,T,U,F=k
 C=set()
 for z,p in enumerate(perm):
  C.update((A[z][i],B[p][j],z)for i,j in R)
  C.update((e,f,z)for e in S[z] for f in F[p])
  C.update((e,f,z)for e in D[z] for f in T[p])
  if not (skip>>z&1):C.update((e,f,z)for e in S[z] for f in T[p])
 return G,K,C
def both():
 g=cluster()
 for p in permutations(range(3)):
  G,K,C=join(g,g,p)
  W={(e,f)for e,f,z in C}
  print('perm',p,len(C),len(W), r.grid(G,K,W)[1], r.graph_counts(G,K,C)[2:])
  if p==(0,1,2):
   for j in range(len(G)):print(''.join(str(sum((i,j,z)in C for z in range(3)))for i in range(len(G))))
if __name__=="__main__":both()

