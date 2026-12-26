from collections import defaultdict, Counter
from itertools import combinations
import random, json, time, sys

def reduce(B,x):
  y=0
  while x:
    b=x.bit_length()-1
    t=B.get(b)
    if t is None:
      top=1<<b;y|=top;x^=top
    else:x^=t
  return y
def insert(B,x):
  while x:
    b=x.bit_length()-1
    if b not in B:B[b]=x;return True
    x^=B[b]
  return False
def rel(B,L):
  dirty=False
  for x in L:dirty|=insert(B,x)
  return dirty
def key(B):
  return tuple((b,reduce(B,x^(1<<b)))for b,x in sorted(B.items()))
def invalid(B):
  return any(not reduce(B,1<<i)for i in B)
def to_graph(E,n=None):
  T=1+max(max(u,v) for u,i,v,p in E)
  n=len(E[0][-1]) if n is None else n
  g=[[] for _ in range(T)]
  for t,(u,i,v,p) in enumerate(E):
    g[u].append((i,v,p,t))
    g[v].append((p[i],u,tuple(p.index(j)for j in range(n)),t))
  return g,n
def edges(line):
  return [(int(u),int(i),int(v),tuple(map(int,p)))for u,i,v,p in (s.split('.')for s in line.split()[2:])]
def build(E,k):
  g,n=to_graph(E);m=len(E)
  # ordered states in the same component of the slot action
  todo={(v,U)for v in range(len(g))for U in combinations(range(n),k)}
  data=[]
  while todo:
    root=min(todo);p0={root:0};L=[root];Z={}
    marked=[];states={}
    for j,(u,U)in enumerate(L):
      pos=(u,tuple(sorted(U)));todo.discard(pos)
      states.setdefault(pos,j)
      pu=p0[u,U]
      marked.append((pu,pos))
      for i,v,p,t in g[u]:
        V=tuple(p[i] for i in U)
        b=1<<(m*U.index(i)+t) if i in U else 0
        tgt=v,V
        if tgt not in p0:
          p0[tgt]=pu^b
          L.append(tgt)
        else:insert(Z,pu^p0[tgt]^b)
    data.append((Z,marked,list(states.values())))
  return data

def layer(Z,marked,roots,m,k,B):
  F=Z.copy()
  rel(F,(r<<(m*i) for i in range(k) for r in B.values()))
  P=[reduce(F,x)for x,_ in marked]
  result=[]
  for i in range(k):
    # take the image of the i-th summand and retain coefficients
    R={};K={}
    for j in range(m):
      if j in B:continue
      x=reduce(F,1<<(j+m*i)); s=1<<j
      while x:
        b=x.bit_length()-1
        if b not in R:R[b]=x,s;break
        y,t=R[b];x^=y;s^=t
      if not x:insert(K,s)
    groups=defaultdict(set);info={}
    def decomp(x):
      s=0;z=0
      while x:
        b=x.bit_length()-1
        if b in R:
          r,t=R[b];x^=r;s^=t
        else:
          r=1<<b;z|=r;x^=r
      return z,s
    for j,((_,node),p)in enumerate(zip(marked,P)):
      z,s=decomp(p);groups[z].add((node,s))
      if j in roots:info[node]=(z,s)
    result.append((list(K.values()),groups,info))
  return result
class Solve:
 def __init__(self,E,k):
  self.E=E;self.k=k;self.m=len(E)
  self.data=build(E,k)
  self.all=frozenset(pos for _,M,_ in self.data for _,pos in M)
  self.stat=Counter();self.best=0;self.cache={}
 def tables(self,B):
  b=key(B)
  if b not in self.cache:
    self.cache[b]=[layer(*comp,self.m,self.k,B) for comp in self.data]
  return self.cache[b]
 def needed(self,L,guard):
  u,c,i,S=guard
  K,G,I=L[c][i]
  z,s=I[u]
  D=set(K)
  D.update(s^t for v,t in G[z] if s!=t and v in S)
  return D
 def saturate(self,B,guards):
  while True:
   L=self.tables(B); D=set()
   for g in guards:
    D.update(self.needed(L,g))
   if not rel(B,D):return L
   if invalid(B):return
 def solve(self,limit=500,randomize=False):
  self.cache={};self.best=0
  self.stat=Counter()
  def rec(B,guards,active):
   self.stat['calls']+=1
   if self.stat['calls']>limit:return
   L=self.saturate(B,guards)
   if not L:self.stat['conflict']+=1;return
   if not active:return B,guards
   n=len(self.all)-len(active);self.best=max(n,self.best)
   opts=[];visited=set()
   for c,comp in enumerate(L):
    for i,(K,G,I)in enumerate(comp):
     if any(not reduce({x.bit_length()-1:x for x in K},1<<j)for j in [x.bit_length()-1 for x in K]):continue
     for u,(z,s)in I.items():
      if u not in active or (c,i,z)in visited:continue
      visited.add((c,i,z))
      g=(u,c,i,active)
      D=self.needed(L,g)
      W=B.copy()
      rel(W,D)
      if invalid(W):continue
      removed={v for v,t in G[z]if v in active}
      opts.append((len(W)-len(B),-len(removed),random.random()if randomize else len(opts),W,g,active-removed))
   if not opts:
    self.stat['stuck']+=1
    return
   # Only use if no new relations? Later guards may add relations.
   opts.sort(key=lambda t:t[:3])
   seen=set()
   for _,__,___,W,g,T in opts:
    if self.stat['calls']>=limit:return
    sig=key(W),g[1:3],T
    if sig in seen:continue
    seen.add(sig)
    ans=rec(W,guards+[g],T)
    if ans:return ans
   self.stat['dead']+=1
  return rec({},[],self.all)
 def peel(self,B):
  L=self.tables(B)
  S=self.all;hist=[]
  while S:
   rm=set()
   for c,comp in enumerate(L):
    for i,(K,G,I)in enumerate(comp):
      for u in I:
       if u in S and not self.needed(L,(u,c,i,S)):rm.add(u)
   if not rm:break
   S-=rm;hist.append(len(rm))
  return S,hist
 def row_space(self,B,maxsize=100000):
  g,n=to_graph(self.E)
  a=tuple(0 for j in range(n))
  todo=[(0,a,tuple(range(n)))];seen=set(todo);rows=set()
  ids=[reduce(B,1<<j) for j in range(self.m)]
  for u,x,p in todo:
   rows.add(x)
   for i,v,q,j in g[u]:
    y=list(x);y[p.index(i)]^=ids[j]
    state=v,tuple(y),tuple(q[t]for t in p)
    if state not in seen:
     seen.add(state);todo.append(state)
     if len(todo)>maxsize:raise OverflowError(len(rows))
  return rows
def stats(E,k,cap=50):
 t0=time.monotonic();s=Solve(E,k)
 t1=time.monotonic()
 print("n",len(E[0][-1]),"E",len(E),"positions",len(s.all),"components",[(len(x),len(y),len(z))for x,y,z in s.data][:9],round(t1-t0,2),"s",flush=True)
 a=s.solve(cap)
 print(bool(a),s.stat,s.best,len(s.cache),round(time.monotonic()-t0,2),flush=True)
 if a:
  B,G=a
  print("equations",key(B),"peel",s.peel(B),flush=True)
  try:
   W=s.row_space(B)
   sys.path.insert(0,"project/search");import construct
   print("size",len(W),"dim",construct.dimension(W),"act",construct.active_counts(list(W)),flush=True)
  except OverflowError as e:print("large",e)
 return s,a
if __name__=="__main__":
 if len(sys.argv)>1:
  stats(edges(open(sys.argv[1]).read().splitlines()[int(sys.argv[2])]),4,100)
 else:
  from swdiagram import one
  R,E,D=one()
  stats(E,3,200)

