from itertools import permutations, product, combinations
from collections import Counter
T=tuple(combinations(range(4),2));M=range(6)
def center(F):
 return set(range(4)).intersection(*(set(T[f])for f in F))
def design():
 # vertices 0 through 5 between stage i and stage i+1. Forest f at stage i transmits right until gap g_f, and left until gap.
 for F in permutations(M):
  if F[0]!=0 or F[1]not in (1,5):continue
  U=[F.index(x)for x in M]
  for G in permutations(M):
   V=[]
   for i in M:
    right=[j for j in M if (i-U[j])%6<(G.index(j)-U[j])%6]
    left=[j for j in M if G[i]!=j and j not in right]
    r,l=center(right),center(left)
    if not r or not l:break
    assert len(r)==len(l)==1 and r!=l
    V.append((r.pop(),l.pop(),len(right)))
   if len(V)==6:yield F,G,V
if __name__=="__main__":
 types=Counter();K=[]
 for F,G,V in design():
  types[F]+=1
  K.append((F,G,V))
 print(len(K),len(types),types.most_common(5))
 print(*K[:4],sep='\n')

