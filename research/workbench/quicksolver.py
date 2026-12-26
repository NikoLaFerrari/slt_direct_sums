from subprocess import Popen,PIPE
from itertools import product,combinations
from collections import defaultdict, Counter
import json,time,sys,random
from pathlib import Path
sys.path.insert(0,"project/search")
import construct
class Sat:
 def __init__(self):
  self.p=Popen(["./quicksolver"],stdin=PIPE,stdout=PIPE,text=True,bufsize=65536)
  self.n=0;self.m=0;self.done=False;self.start=time.monotonic()
 def var(self,freeze=False):
  self.n+=1
  if freeze:self.p.stdin.write(f'2147483645 {self.n}\n')
  return self.n
 def phase(self,k):self.p.stdin.write(f'2147483646 {k}\n')
 def add(self,*c):
  self.p.stdin.write(' '.join(map(str,c))+' 0\n')
  self.m+=1
 def any(self,c):
  c=list(c)
  if len(c)==1:return c[0]
  r=self.var();self.add(-r,*c)
  for z in c:self.add(-z,r)
  return r
 def solve(self,lim=100000,assume=(),cap=None):
  if cap==None:cap=self.n
  self.p.stdin.write(f'2147483647 {cap} {lim} {len(assume)} '+' '.join(map(str,assume))+'\n')
  self.p.stdin.flush()
  r,*v=map(int,self.p.stdout.readline().split());self.status=r;self.v=set(v)
  return r
 def elapsed(self):return round(time.monotonic()-self.start,2)
 def close(self):
  if not self.done:
   self.p.stdin.close();self.p.wait();self.done=True
 def __del__(self):self.close()
def project(w,S):return tuple(w[i] for i in S)
def table(sat,R,S):
 cells=defaultdict(list)
 for r,v in R.items():cells[project(r,S)].append(v)
 return {k:sat.any(li) for k,li in cells.items()}
def forbid_box(sat,T,force=None):
 coords=[set(c) for c in zip(*T)]
 for box in product(*(combinations(v,2) for v in coords)):
  if force and not force(box):continue
  rows=[T.get(u) for u in product(*box)]
  if all(rows):sat.add(*(-t for t in rows))
def maskaxes(T):
 F=[defaultdict(list) for a in range(len(next(iter(T))))]
 for w,x in T.items():
  for i,t in enumerate(F):t[w[:i]+w[i+1:]].append(x)
 return {w:[tuple(x for x in t[w[:i]+w[i+1:]] if x!=v) for i,t in enumerate(F)] for w,v in T.items()}
def mini(core,tries=3):
 c=core
 for k in range(tries):
  L=list(c);random.shuffle(L)
  for t in L:
   if t in c:
    u=construct.peel(c-{t})
    if u:c=u
  if len(c)==2**len(next(iter(c))):break
 return c
def cut(sat,Ts,m=1):
 msg=[]
 for k,T in Ts.items():
    c=construct.peel(w for w,v in T.items() if v in sat.v)
    if c:
     msg.append(len(c))
     for i in range(m):
      f=mini(c,1);sat.add(*(-T[x] for x in f))
 return msg
def presence(sat,T):
 # Some row must be initially peelable
 A=maskaxes(T)
 flags=[]
 for w,v in T.items():
  for n in A[w]:
   h=sat.var()
   sat.add(-h,v)
   for t in n:sat.add(-h,-t)
   flags.append(h)
 sat.add(*flags)
def mindegree(sat,T,k,split=None):
 A=maskaxes(T)
 for w,v in T.items():
  ns=[u for u in A[w] if u]
  for blocked in combinations(ns,len(ns)-k+1 if len(ns)>=k else 0):
   sat.add(-v,*(u for neigh in blocked for u in neigh))
  if split:
   for part in split:
    for blocked in combinations([A[w][i] for i in part],len(part)-1):
     sat.add(-v,*(u for neigh in blocked for u in neigh))
