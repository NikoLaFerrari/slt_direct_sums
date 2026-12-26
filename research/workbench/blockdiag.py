from collections import defaultdict, Counter, deque
from itertools import product,combinations

def comp(adj):
 seen=set()
 for x in adj:
  if x in seen:continue
  C=[x];seen.add(x)
  for v in C:
   for y,mp in adj[v]:
    if y not in seen:C.append(y);seen.add(y)
  yield C
def consistency(adj,C,values):
 deg={x:len(adj[x])for x in C}
 q=deque(x for x in C if deg[x]<=1 and x not in values)
 while q:
  v=q.popleft();deg[v]=-1
  for y,_ in adj[v]:
   if deg[y]>=0:
    deg[y]-=1
    if deg[y]==1 and y not in values:q.append(y)
 Q=list(values)
 while Q:
  v=Q.pop()
  for y,mp in adj[v]:
   if deg[y]<0:continue
   if values[v] not in mp:return False
   a=mp[values[v]]
   if y not in values:values[y]=a;Q.append(y)
   elif values[y]!=a:return False
 return True
class Families:
 def __init__(self,blocks,k=4,group=lambda U:True):
  self.blocks=blocks
  d=self.d=len(next(iter(blocks[0])))
  self.order=k
  self.group=group
  self.nodes=set()
  self.lines=lines=defaultdict(list)
  for b,B in enumerate(blocks):
   for U in combinations(range(d),k):
    if not group(U):continue
    for w in {tuple(W[i]for i in U)for W in B}:
     t=b,U,w
     self.nodes.add(t)
     for l,i in enumerate(U):
      state=b,i,tuple((j,x)for j,x in zip(U,w)if j!=i)
      lines[state].append((t,w[l]))
 def prepare(self,edges):
  d=self.d
  adj=defaultdict(list)
  for b,c,p,M in edges:
   N=[None]*d
   for i,L in enumerate(M):
    N[p[i]]={y:x for x,y in L.items()}
    assert len(N[p[i]])==len(L)
   for K in combinations([i for i in range(d)if M[i]],self.order-1):
    for i in range(d):
     if i in K or not self.group(tuple(sorted(K+(i,)))):continue
     for X in product(*(M[j]for j in K)):
      L=b,i,tuple(zip(K,X))
      R=c,p[i],tuple(sorted((p[j],M[j][x])for j,x in zip(K,X)))
      adj[L].append((R,M[i]))
      adj[R].append((L,N[p[i]]))
  self.adj=dict(adj)
  self.comps=[C for C in comp(adj) if any(v in self.lines for v in C)]
  self.free=[L for v,L in self.lines.items()if v not in adj]
 def core(self,verbose=False,eligible=None):
  nodes=set(self.nodes if eligible is None else eligible)
  free,adj,clusters=self.free,self.adj,self.comps
  sizes=[]
  while nodes:
   sizes.append(len(nodes))
   left=[]
   gone=set()
   for L in free:
    W=[v for v,a in L if v in nodes]
    if len(W)==1:gone.update(W)
    if len(W)>1:left.append(L)
   free=left
   live=[]
   for C in clusters:
    values={};D=[]
    conflict=False
    for v in C:
     for node,a in self.lines.get(v,()):
      if node in nodes:
       if v in values:
        conflict=True;break
       values[v]=a;D.append(node)
     if conflict:break
    if conflict:live.append(C)
    elif values:
     if consistency(adj,C,values):gone.update(D)
     else:live.append(C)
   if not gone:break
   clusters=live;nodes-=gone
  if verbose:
   print('hist',sizes,len(nodes),flush=True)
  return nodes
def exchange(d,a,b):
 p=list(range(d));p[a]=b;p[b]=a;return tuple(p)
def histogram(nodes,names="XYABZUV"):
 return dict(sorted(Counter("".join(names[i]for i in U)for b,U,w in nodes).items()))
def one_switch():
 import sys
 sys.path.insert(0,"project/search")
 import switch_graphs as sw
 P={w+(0,)for w in sw.one_switch()}
 T=Families([P],3)
 for opt in range(4):
  E=[]
  for w in P:
   if w[:3]not in ((0,0,0),(1,0,1)):continue
   M=[{a:a for a in range(3)} if (opt>>(i//2)&1)and i!=0 else {x:x} if i!=0 else {} for i,x in enumerate(w)]
   if opt&1:M[1]={0:0};M[3]={0:0}
   E.append((0,0,exchange(4,1,3),M))
  T.prepare(E)
  print(opt,histogram(T.core(True),"AXZU"))
if __name__=="__main__":one_switch()

