from gluefull import *
from itertools import permutations
F=sorted(initial());G=combine(F)
def build(H,M):
 n=len(H)
 S=maskaxes({w:j for j,w in enumerate(H)})
 N=[]
 for i,w in enumerate(H):
  Q=[]
  for j,X in enumerate(S[w]):
   Q.append(set(X)|({i}if any(w[j]not in g[j]and all(w[k]in g[k]for k in range(len(w))if k!=j)for g in M)else set()))
  N.append(Q)
 return N
N=build(F,G)
def possible(L):
 S=set(range(len(F)))
 while S:
  U={k for k in S if all(N[k][i]&S for i in L)and sum(bool(x&S)for x in N[k])>=4}
  if U==S:break
  S=U
 return S
def check(L,R,P):
 A=possible(L);B=possible(R)
 T=list(sorted(set(range(5))-set(L)))
 pairs=set(product(A,B));hist=[]
 while pairs:
  hist.append(len(pairs))
  for i in L:pairs={(x,y)for x,y in pairs if any((u,y)in pairs for u in N[x][i])}
  for j in R:pairs={(x,y)for x,y in pairs if any((x,v)in pairs for v in N[y][j])}
  for i,j in zip(T,P):
   pairs={(x,y)for x,y in pairs if any((u,v)in pairs for u in N[x][i]|{x} for v in N[y][j]|{y} if u!=x or v!=y or x in N[x][i]or y in N[y][j])}
  if len(pairs)==hist[-1]:break
 return pairs,hist
if __name__=="__main__":
 print({L:len(possible(L)) for L in combinations(range(5),2)})
 for P in permutations((2,3,4)):
  C,hist=check((0,1),(0,1),P)
  print(P,len(C),hist,flush=True)
