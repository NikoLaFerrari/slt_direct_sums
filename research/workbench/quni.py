from compact8 import *
from clusat import optimize
from itertools import combinations_with_replacement
def qi(n=4,m=6,limit=4):
 V=range(n);E=list(combinations(V,2));roots=[tuple(V[:1])+p for p in permutations(V[1:])]
 perms=[{e:tuple(sorted((p[e[0]],p[e[1]])))for e in E}for p in roots]
 for l in combinations_with_replacement(E,m):
  if any(sum(x in e for e in l)<(2 if x==0 else 3)for x in V):continue
  if any(tuple(sorted(p[e]for e in l))<l for p in perms):continue
  h=Graph(list(l));candidates=[sum(1<<j for j in c)for k in range(2,min(m,n+1))for c in combinations(range(m),k)if h.core(c,True)==set(c)and h.rank(c)==1 and set(c)&h.N[0]]
  found=0
  for a,b,c in combinations(candidates,3):
   if (a&b)|(b&c)|(c&a)!=(1<<m)-1:continue
   Q=[{i for i in range(m)if t>>i&1}for t in (a,b,c)]
   if r.palette(l,{(i,z)for z,q in enumerate(Q)for i in q})[0]:continue
   yield list(l),Q
   found+=1
   if found>=limit:break
def extend(G,Q,extras=0):
 G=list(G);V=max(chain(*G))+1
 A=[]
 for z,q in enumerate(Q):
  P=set(q);w=set(chain(*(G[e]for e in P)))|set(range(V,V+extras))
  seen={G[e]for e in q}
  for e in combinations(sorted(w),2):
   if e not in seen:P.add(len(G));G.append(e)
  A.append(P)
 assert not r.palette(G,{(e,z)for z,q in enumerate(A)for e in q})[0]
 return G,A,Q
if __name__=="__main__":
 for n,m in [(3,5),(3,6),(4,6),(4,7),(5,7)]:
  v=list(qi(n,m))
  print(n,m,len(v),v[:1],flush=True)
  if len(sys.argv)>1:
   for j,(G,Q) in enumerate(v[:8]):
    for t in range(int(sys.argv[1]),int(sys.argv[2])):
     g=extend(G,Q,t)
     for mode in ('fn','n'):
      for p in [(0,1,2),(0,2,1),(1,0,2),(2,1,0)]:
       label='k'+''.join(map(str,[n,m,j,t]))+mode+''.join(map(str,p))
       if optimize(g,g,p,mode,60,3000,label=label):break

