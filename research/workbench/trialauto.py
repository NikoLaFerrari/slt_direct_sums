from multi_cond import *
from itertools import permutations
class New(MNet):
 def copy(self):
  b=MNet.copy(self);b.__class__=New;return b
 def block(self,U,j,passive,limit=500):
  # All words fixing the other three coordinates, with moving base slot tracked.
  start=(tuple(x for x in U if x!=j),j)
  seen={start:0};L=[start]
  pairs=[];L0=[]
  for t,(X,k) in enumerate(L):
   if X[-1]<self.n and tuple(sorted(X+(k,))) in passive:
    L0.append((t,k))
   for w in range(len(self.C)):
    uv=tuple(self.E[j0][w] for j0 in X)
    if min(uv)<0:continue
    dest=tuple(sorted(uv)),self.C[w][1][k]
    if dest not in seen:
     seen[dest]=len(L);L.append(dest)
    q=seen[dest]
    if q>=t:pairs.append((t,w,q))
   if len(L)>limit*30:raise Overflow
  # Every accepted state carries the distinguished label at its fourth slot.
  V=self.V;E=self.E;nold=len(V)
  for X,k in L:self.new(k)
  par=list(range(len(V)))
  def root(t):
   while par[t]!=t:
    par[t]=par[par[t]]
    t=par[t]
   return t
  todo=[(nold+t,k) for t,k in L0]
  for t,w,q in pairs:
   x=t+nold;y=q+nold
   E[x][w]=y;E[y][w^1]=x
  while todo:
   x,y=todo.pop();x=root(x);y=root(y)
   if x==y:continue
   if x>y:x,y=y,x
   assert V[x]==V[y]
   par[y]=x
   for w,z in enumerate(E[y]):
    if z<0:continue
    if E[x][w]<0:E[x][w]=z
    elif root(E[x][w])!=root(z):todo.append((E[x][w],z))
  for j,(a,p) in enumerate(self.C):
   if E[a][j]!=-1 and root(E[a][j])==p[a]:raise Conflict
  idx=[i for i in range(len(V)) if par[i]==i]
  if len(idx)>limit:raise Overflow
  # Detect any previously unrecorded equality or transition, even if the
  # number of states happens to be unchanged by the fold.
  mp={v:j for j,v in enumerate(idx)}
  self.V=[V[x] for x in idx]
  self.E=[[mp[root(z)] if z>=0 else -1 for z in E[x]]for x in idx]
  return (len(idx)!=nold or any(root(x)!=x for x in range(nold)))
def attempt2(C,n,T,d,cap=40,limit=35):
 A=set(U for j in range(T)for U in combinations(range(j*n,j*n+n),d+1))
 comp,marks=cmpts(C,A)
 eq=equiv(C,A);K=len(eq)
 best=[0];stats=Counter()
 def rec(net,R,conds):
  if not R:return net,conds
  opts=[]
  for U in eq:
   if U not in R:continue
   for j in U:
    m=marks[comp[U,j]]
    if any(v in R and w in R for v,w in m):continue
    opts.append((int(bool(m)),U,j))
  random.shuffle(opts);opts.sort(key=lambda t:(t[0],-len(eq[t[1]])))
  tried=set()
  for _,U,j in opts:
   if stats['calls']>=cap:return
   k=comp[U,j]
   if k in tried:continue
   tried.add(k)
   group=eq[U];K2=set(group)
   for Y in R:
    if any(comp[Y,y]==k for y in Y):K2.add(Y)
   assert all(not(eq[Y]&K2)or eq[Y].issubset(K2) for Y in eq)
   nxt=[(U,j,R)]+conds
   stats['calls']+=1
   b=net.copy()
   try:b.guard(nxt,limit)
   except Overflow:
    stats['overflow']+=1
    continue
   except Conflict:
    stats['conflict']+=1
    continue
   done=len(A)-len(R-K2)
   if done>best[0]:best[0]=done
   t=rec(b,R-K2,nxt)
   if t:return t
  stats['dead']+=1
 ans=rec(New(C),A,[])
 return ans,best[0],K,stats
def single(n):
 S=list(permutations(range(n)))
 for A in [(0,1,2),(1,0,2)]:
  L=[[(i,p)for p in S if p[i]==k and (i!=k or p<=inv(p))]for i,k in enumerate(A)if i<=k]
  for y in product(*L):yield arrows(y)
if __name__=="__main__":
 for n in map(int,sys.argv[1:]):
  stat=Counter()
  for j,C in enumerate(single(n)):
   ans,depth,size,stats=attempt2(C,n,1,2,30,30)
   if ans:
    print("found",C[::2],depth,len(ans[0].V),flush=True)
    break
   stat[depth]+=1
  print(n,stat,flush=True)
