from glue import *
from itertools import permutations
def single(V,i):return {w[:i]+w[i+1:] for w in V}
points=list(combinations(range(6),3))
def code(T,permute=False):
 # map t to letters in sorted coordinates of J
 encs=product(permutations(range(3)),product(permutations((1,2,3)),repeat=3) if permute else [((1,2,3),)*3])
 seen={}
 for order,per in encs:
  def e(r):
   return tuple((0,)+per[j] for j in [])+tuple(((0,)+per[j])[r[order[j]]] for j in range(3))
  u=Counter(e(r[1:]) for r in T)
  d=tuple((frozenset(r[:j]+r[j+1:] for r in u if r[j]==0 and r.count(0)==1 and u[r]==1),frozenset(r[:j]+r[j+1:] for r in u if r[j]==0 and r.count(0)==1))for j in range(3))
  if d not in seen:seen[d]=(order,per)
 return list(seen),list(seen.values())
def solve(T,permute,timeout=50000):
 D,encs=code(T,permute)
 m=len(D)
 print(m,flush=True)
 ok={}
 for i,j in product(range(3),repeat=2):
  ok[i,j]=[sum(1<<l for l,r in enumerate(D) if d[i][0]<=r[j][1] and r[j][0]<=d[i][1])for d in D]
 edges=[]
 for J in points:
  e=[]
  for t,K in enumerate(points):
   if len(set(J)&set(K))==2:
    i=next(i for i,v in enumerate(J) if v not in K)
    j=next(i for i,v in enumerate(K) if v not in J)
    e.append((t,ok[i,j]))
  edges.append(e)
 calls=0
 def rec(X,un):
  nonlocal calls
  calls+=1
  if not un:return [encs[u.bit_length()-1] for u in X]
  r=min(un,key=lambda i:X[i].bit_count())
  opts=list(construct.indices(X[r]))
  if not permute:random.shuffle(opts)
  un=un-{r}
  for z in opts:
   Y=X.copy();Y[r]=1<<z
   for t,data in edges[r]:
    if t not in un:continue
    Y[t]&=data[z]
    if not Y[t]:break
   else:
    y=rec(Y,un)
    if y:return y
    if calls>timeout:return
 sol=rec([1]+[(1<<m)-1]*19,set(range(20)))
 print(calls,bool(sol),flush=True)
 return sol
def lift(T,S):
 F=[]
 for J,(ordr,ps) in zip(points,S):
  for a,*r in T:
   v=[0]*6
   for i,x in enumerate(J):v[x]=((0,)+tuple(ps[i]))[r[ordr[i]]]
   F.append(((J,a),*v))
 return F
def run():
 for p in sys.argv[1:]:
  V=decode(json.loads(Path(p).read_text().splitlines()[-1]))
  for i in [0,1]:
   T=single(V,i);print(p,i)
   sol=solve(T,False) or solve(T,True)
   if sol:
    print('SUCCESS',p,i)
    Path(p[:-6]+f'_way{i}.json').write_text(json.dumps(sol))
    F=lift(T,sol)
    C=construct.Product(F,F).solve()
    print(len(F),C.history,construct.dimension(F))
if __name__=="__main__":run()
