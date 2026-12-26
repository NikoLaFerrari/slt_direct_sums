from quicksolver import *
from math import comb
from itertools import chain
class Graph:
 def __init__(self,E,root=0):
  self.E=E; self.root=root
  self.vertices=sorted(set(chain(*E)));self.n=len(self.vertices)
  self.ids=range(len(E));self.N={v:{e for e in self.ids if v in E[e]}for v in self.vertices}
  self.moves={(i,k):tuple(j for j in self.N[v] if j!=i)for i,u in enumerate(E)for k,v in enumerate(u)}
  self.plain=[k for k in self.moves];self.weak=[(i,k)for i,k in self.moves if self.E[i][k]!=root]
 def core(self,S,rooted=False):
  P=set(S)
  while P:
   T=P-{i for i in P for k,v in enumerate(self.E[i])if (not rooted or v!=self.root)and not any(j in P for j in self.moves[i,k])}
   if len(T)==len(P):break
   P=T
  return P
 def rank(self,S):
  n=0;p={v:v for v in self.vertices}
  for i in S:
   u,v=self.E[i]
   while u!=p[u]:u=p[u]
   while v!=p[v]:v=p[v]
   if u==v:n+=1
   else:p[u]=v
  return n
def zgraph(m):return Graph([(0,)]*m,None)
def graph_from(s):
 if s[0]=='z':return zgraph(int(s[1:]))
 if s[0]=='k':
  n=int(s[1]);return Graph(list(combinations(range(n),2)))
 if s[0]=='b':
  a,b=map(int,s[1:3]);return Graph(list(product(range(a),range(a,a+b))))
 if s[0]=='d':
  # double wheel
  n=int(s[1:]);return Graph([(0,i) for i in range(1,n)]+[(i,i%(n-1)+1)for i in range(1,n)]*2)
 if s[0]=='w':
  n=int(s[1:]);return Graph([(0,i) for i in range(1,n)]+[(i,i%(n-1)+1)for i in range(1,n)])
 return Graph([tuple(map(int,t))for t in s.split('.')])
class Pair:
 def __init__(self,A,B):
  self.A=A;self.B=B;self.ids=list(product(A.ids,B.ids))
  self.N=[{},{}]
  self.zmask=1<<len(self.ids)
  self.weak=[];self.plain=[]
  for a,b in self.ids:
   for j,(g,i) in enumerate(((A,a),(B,b))):
    self.N[j][a,b]=[]
    for k,v in enumerate(g.E[i]):
     L=tuple((x,b)if j==0 else(a,x)for x in g.moves[i,k])
     self.N[j][a,b].append(L)
     self.plain.append(((a,b),L))
     if v!=g.root:self.weak.append(((a,b),L))
  self.arr=[defaultdict(list),defaultdict(list)]
  for mode,ls in enumerate([self.plain,self.weak]):
   for p,N in ls:self.arr[mode][p].append(N)
 def peel(self,S,weak=False):
  m=self.arr[int(weak)]
  while S:
   T={p for p in S if all(any(v in S for v in L)for L in m[p])}
   if len(T)==len(S):break
   S=T
  return S
 def minimal(self,S,weak=False):
  T=list(S);random.shuffle(T)
  for v in T:
   if v in S:
    C=self.peel(S-{v},weak)
    if C:S=C
  return S
 def closure(self,S,allbad=False,depth=False):
  # Return forbidden implications with guards for robustness.
  res=[]
  for g,n in [(self.A,0),(self.B,1)]:
   choices=[]
   # For each point, does deleting an entire edge of the projection kill it?
   supports={p:set() for p in S}
   for i in {p[n]for p in S}:
    Q=self.peel({p for p in S if p[n]!=i},True)
    for p in S-Q:supports[p].add(i)
   for p,e in supports.items():
    c=g.core(e)
    if c:
     res.append((p,n,c))
     if not allbad:return res
  return res
def atleast(s,L,k):
 for U in combinations(L,len(L)-k+1):s.add(*U)
def simple(A,B,multi=2):
 T=Pair(A,B);s=Sat()
 H={p:s.var(True) for p in T.ids}
 s.add(*H.values())
 for p,L in T.weak:s.add(-H[p],*(H[x]for x in L))
 for k in A.ids:atleast(s,[H[k,i]for i in B.ids],multi)
 for k in B.ids:s.add(*(H[i,k]for i in A.ids))
 return T,s,H
def sample(a,b,mode='',seconds=20,verbose=False):
 A=graph_from(a);B=graph_from(b)
 T,s,H=simple(A,B,3 if '3'in mode else 2 if B.root is None else 1)
 if B.root is None:
  for i in range(len(B.E)-1):
   s.add(-H[0,i+1],H[0,i])
  for i in B.ids:
   for k in range(min(len(A.E),3)):
    if 'h'in mode:atleast(s,[H[j,i]for j in A.ids],5)
 if 's'in mode and a==b:
  for i,j in H:s.add(-H[i,j],H[j,i])
 s.add(*[H[x]for x in T.ids if 0 in A.E[x[0]]])
 if 'f'in mode:
  for i,j in H:
   if 0 in A.E[i] and i!=0:s.add(-H[i,0])
  s.add(H[0,0])
 if 'd'in mode:
  for x in H:s.phase(-H[x])
 labels=Counter()
 t0=time.monotonic()
 for step in range(20000):
  if s.solve(5000)!=10 or time.monotonic()-t0>seconds:break
  S={p for p,v in H.items()if v in s.v}
  P=T.peel(S)
  if P:
   labels['core']+=1
   for i in range(2 if len(P)<30 else 1):
    C=T.minimal(P)
    s.add(*(-H[x]for x in C))
   continue
  labels['peel']+=1
  R=T.closure(S,True)
  if not R:
   print('pass',a,b,mode,len(S),s.elapsed(),sorted(S),flush=True)
   Path('root-'+a+'-'+b+'-'+mode+'.json').write_text(json.dumps(sorted(S)))
   return True
  # Forbid resulting constraints by exact forcing.
  for p,n,c in R[:3]:
   # p cannot be present unless some additional member outside current set is active
   # To reach any edge i in c, eliminate incident implications using witnesses.
   guard=set()
   for i in c:
    Q=T.peel({t for t in S if t[n]!=i},True)
    Q0={t for t in S if t[n]!=i}
    while Q0 and p in Q0:
     drop=set()
     for t in Q0:
      for L in T.arr[1][t]:
       if not any(w in Q0 for w in L):
        drop.add(t)
        guard.update(v for v in L if v[n]!=i and v not in S)
        break
     if not drop:raise ValueError
     Q0-=drop
   s.add(-H[p],*(H[v]for v in guard))
 print('end',a,b,mode,dict(labels),s.status,s.elapsed(),flush=True)
 return False
if __name__=="__main__":
 for a in sys.argv[3:]:
  if sys.argv[1]=='self':sample(a,a,sys.argv[2])
  else:sample(a,sys.argv[1],sys.argv[2])
