from gluefull import *
from random import Random
def applicable(H,P,zero={0,1}):
 F=defaultdict(set)
 for w,i in P:
  if i in zero and w[i]==0:return False
 return True
class Search:
 def __init__(self,H,P,zero={0,1},hint="tight",proj=4):
  self.H=H;self.P=P;self.zero=zero
  s=self.s=Sat()
  self.c=list(map(set,zip(*H)))
  self.m=Packed(H,proj)
  self.D=[]
  for w,i in P:
   g={(k,x):s.var(True) for k,c in enumerate(self.c)for x in c}
   self.D.append(g)
   for j,x in enumerate(w):s.add(g[j,x]if j==i else -g[j,x])
   for k in zero:s.add(-g[k,0])
   for (k,x),t in g.items():s.phase(t if hint=='tight'else -t)
  self.caps=s.n;self.T=[]
  for J,T,ids,A,r in self.m.test:
   V={w:[s.var(True) for _ in J]for w in T}
   for w,B in V.items():
    for g in self.D:
     v=[g[j,x]for j,x in zip(J,w)]
     for i,z in enumerate(v):s.add(-z,B[i],*v[:i],*v[i+1:])
     # Any flag must involve at least one mark (not enforced for solutions)
   self.T.append((J,T,ids,A,V))
  self.cap=s.n
 def flags(self,V,w):
  return {i for i,z in enumerate(V[w])if z in self.s.v}
 def peel(self,case,fix=None):
  j,T,ids,A,V=case
  s=self.s
  R=(1<<len(T))-1
  Z=[V[w]for w in T]
  if fix is None:fix=s.v
  while R:
   before=Q=R
   while Q:
    b=Q&-Q;c=b.bit_length()-1;Q^=b
    for i,(a,v)in enumerate(A[c]):
     if not a&R and Z[c][i] not in fix:
      R^=b;break
   if R==before:return R
  return R
 def conflict(self,case,n=2):
  J,T,ids,A,V=case
  R=self.peel(case)
  if not R:return []
  B=[V[w]for w in T]
  def need(R):
   W=[]
   while R: b=R&-R;W.append(b.bit_length()-1);R-=b
   R=sum(1<<j for j in W)
   return {B[c][i] for c in W for i,(a,v) in enumerate(A[c]) if not a&R}
  L=need(R);out=[]
  for _ in range(n):
   z=list(L);random.shuffle(z);M=L
   for a in z:
    if a not in M:continue
    V2=self.peel(case,M-{a})
    if V2:M=need(V2)
   if M not in out:out.append(M)
  return out
 def get(self):
  return [tuple({x for x in c if g[k,x] not in self.s.v}for k,c in enumerate(self.c))for g in self.D]
 def solve(self,n=1000,conf=30000,v=True):
  s=self.s
  if v:print('start',len(self.H),len(self.P),s.n,s.m,s.elapsed(),flush=True)
  for t in range(n):
   if s.solve(conf)!=10:
    if v:print('end',s.status,t,s.elapsed(),flush=True)
    s.close();return False if s.status==20 else None
   B=[]
   for case in self.T:
    A=self.conflict(case)
    for M in A:
     s.add(*(-v for v in M));B.append(len(M))
   if not B:
    G=self.get()
    M=0
    for g in G:M|=self.m.aut(g)
    assert self.m.valid(M)
    if v:print('success',len(G),t,s.elapsed(),flush=True)
    s.close();return G
   if v and t%50==0:print(t,B,s.elapsed(),flush=True)
  s.close()
def target(H,i,mode=3):
 if mode==3:return [(w,k)for w,k in ports(H,6)if min(w[:2]) or k==i or k<2]
 return list(ports(H,mode))
def main():
 random.seed(183)
 for f in sys.argv[1:]:
  H=initial()if f=='pair'else decode(Path(f).read_text().splitlines()[-1])
  for i in [3,2,4]:
   P=target(H,i)
   print(f,i,len(P),flush=True)
   if not applicable(H,P):continue
   g=Search(H,P).solve(450,15000)
   if g:
    print(g,flush=True)
    Path(f+'-'+str(i)+'.masks').write_text(repr([sorted(H),P,g]))
if __name__=="__main__":main()
