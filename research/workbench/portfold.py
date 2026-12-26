from port import *
from collections import deque
from itertools import combinations
# Partial signed transitions on label states above slots.
class Conflict(Exception):pass
class Overflow(Exception):pass

class Net:
 def __init__(self,C):
  self.C=C;self.n=len(C[0]);self.V=list(range(self.n))
  self.E=[[C[k][i] if k!=i else -1 for k in range(5)] for i in self.V]
  for k in range(5):
   t=self.new(k);self.E[k][k]=t;self.E[t][k]=k
 def new(self,k):
  j=len(self.V); self.V.append(k);self.E.append([-1]*5);return j
 def copy(self):
  r=Net.__new__(Net);r.C=self.C;r.n=self.n;r.V=self.V.copy();r.E=[x.copy() for x in self.E];return r
 def sizes(self):
  c=Counter(self.V)
  return [c[j]for j in range(self.n)]
 def image(self,r,i):
  if i not in self.images:raise KeyError
 def block(self,U,j,passive,limit=500):
  # All words fixing the other three coordinates, with moving base slot tracked.
  start=(tuple(x for x in U if x!=j),j)
  seen={start:0};L=[start]
  pairs=[];L0=[]
  for t,(X,k) in enumerate(L):
   if X[-1]<self.n and tuple(sorted(X+(k,))) in passive:
    L0.append((t,k))
   for w in range(5):
    u,v,z=self.E[X[0]][w],self.E[X[1]][w],self.E[X[2]][w]
    if min(u,v,z)<0:continue
    dest=tuple(sorted((u,v,z))),self.C[w][k]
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
   E[x][w]=y;E[y][w]=x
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
  for j in range(5):
   if root(E[j][j])==j:raise Conflict
  idx=[i for i in range(len(V)) if par[i]==i]
  if len(idx)>limit:raise Overflow
  # Detect any previously unrecorded equality or transition, even if the
  # number of states happens to be unchanged by the fold.
  mp={v:j for j,v in enumerate(idx)}
  self.V=[V[x] for x in idx]
  self.E=[[mp[root(z)] if z>=0 else -1 for z in E[x]]for x in idx]
  return (len(idx)!=nold or any(root(x)!=x for x in range(nold)))
 def guard(self,cond,limit=500):
  for _ in range(60):
   old=(len(self.V),sum(e!=-1 for r in self.E for e in r))
   change=False
   for U,j,passive in cond:
    if self.block(U,j,passive,limit):change=True
   new=(len(self.V),sum(e!=-1 for r in self.E for e in r))
   if not change and old==new:return
  raise Overflow
 def complete(self,big=0):
  # Complete missing involutions by a deterministic matching.
  r=self.copy()
  k=max(r.sizes())+big
  for i,t in enumerate(r.sizes()):
   for _ in range(k-t):r.new(i)
  for c in range(5):
   for j in range(self.n):
    q=self.C[c][j]
    if q<j:continue
    X=[i for i,v in enumerate(r.V) if v==j and r.E[i][c]<0]
    Y=[i for i,v in enumerate(r.V) if v==q and r.E[i][c]<0]
    assert len(X)==len(Y)
    for x,y in zip(X,Y):r.E[x][c]=y;r.E[y][c]=x
  return r

def valid(C,R,U,j):
 # Naked port reachability with the other three coordinates held fixed.
 l0=(tuple(i for i in U if i!=j),j);seen={l0};L=[l0]
 for T,k in L:
  for w in range(5):
   if w in T:continue
   a=C[w]
   v=tuple(sorted(a[i]for i in T)),a[k]
   if w==k and tuple(sorted(T+(k,))) in R and tuple(sorted(v[0]+(v[1],))) in R:return False
   if v not in seen:
    seen.add(v);L.append(v)
 return True

def test(c,cap=100,limit=300,verbose=False):
 stats=Counter();depth=[0];ex=[0]
 def rec(a,R,cond):
  if len(cond)>depth[0]:
   depth[0]=len(cond)
   if verbose:print(' depth',depth[0],a.sizes(),[(u,j)for u,j,r in cond[-2:]],flush=True)
  if not R:return a,cond
  opts=[]
  for U in R:
   for j in U:
    if valid(c,R,U,j):opts.append((U,j))
  random.shuffle(opts);opts.sort(key=lambda t:(t[1]!=5))
  for U,j in opts:
   if ex[0]>=cap:return
   stats['try']+=1
   b=a.copy();new=cond+[(U,j,R)]
   try:b.guard(new,limit)
   except Overflow:
    stats['overflow']+=1
    continue
   except Conflict:
    stats['conflict']+=1
    continue
   ex[0]+=1
   t=rec(b,R-{U},new)
   if t:return t
  stats['dead']+=1
 ans=rec(Net(c),set(combinations(range(len(c[0])),4)),[])
 return ans,depth[0],stats
def orbit(b,cap=100000):
 root=tuple(range(b.n));V=[root];seen=set(V)
 for x in V:
  for c in range(5):
   y=tuple(b.E[x[b.C[c][j]]][c] for j in range(b.n))
   if y not in seen:
    seen.add(y);V.append(y)
    if len(V)>cap:return None
 return V
if __name__=="__main__":
 for i,c in enumerate(readsets(sys.argv[1])):
  ans,d,stats=test(c,int(sys.argv[2]),200,True)
  print(i,d,stats,bool(ans),flush=True)
  if ans:
   b,cond=ans
   print("net",b.sizes(),b.E,flush=True)
   for big in [0,1,2]:
    T=orbit(b.complete(big))
    if T:print(big,len(T),summary(T),flush=True)
