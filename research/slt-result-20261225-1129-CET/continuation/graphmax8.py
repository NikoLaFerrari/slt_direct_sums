"""Candidate programs for the graph product cube problem, n=8."""
from itertools import combinations as choose, product
from pathlib import Path
import tempfile,subprocess as sp,sys,time,os
from shatters import binom,solver,subsets
N=256
U=255
T=list(binom(8,3))
Z=list(range(N))
def wt(x):return x.bit_count()
def onebits(x):
 while x:
  i=x&(-x)
  yield i
  x^=i
def turn(x,i,j):
 a=((x>>i)^(x>>j))&1
 return x^(a<<i)^(a<<j)
def fliprow(i):return 1+i
class Cube:
 def __init__(self):
  self.cl=[];self.n=512;self.mv={}
  self.A=[1+i for i in Z]
  self.B=[257+i for i in Z]
  self.f=[self.A,self.B]
 def new(self):
  self.n+=1;return self.n
 def clause(self,*a):
  self.cl.append(a)
 def base(self,exact=True):
  for j,arr in enumerate(self.f):
   self.clause(arr[0])
   for t in T:
    pat={p:self.new()for p in subsets(t)if p}
    self.mv[j,t]=pat
    self.clause(*pat.values())
    for p,v in pat.items():
     for x in subsets(U^t):
      self.clause(-v,-arr[x|p])
    if exact:
     for u,v in choose(pat.values(),2):self.clause(-u,-v)
   if exact:
    for x in Z[1:]:
     self.clause(arr[x],*[self.mv[j,t][t&x] for t in T if t&x])
 def partner(self,j=0,compact=0,largest=8):
  A=self.f[j];B=self.f[1-j]
  # v[s,x] represents: some B submask of s contains s minus x.
  memo={}
  def can(s,x):
   if x==s:return B[0]
   if not x:return B[s]
   if (s,x) in memo:return memo[s,x]
   if compact:
    i=x&(-x)
    args=[can(s,x^i),can(s^i,x^i)]
   else:
    args=[B[s^u]for u in subsets(x)]
   v=memo[s,x]=self.new()
   self.clause(-v,*args)
   for a in args:self.clause(v,-a)
   return v
  for s in Z[1:]:
   options=[]
   for x in subsets(s):
    if wt(x)>largest or wt(s^x)>largest:continue
    if not x:options.append(B[s]);continue
    if x==s:options.append(A[s]);continue
    v=can(s,x)
    e=self.new()
    self.clause(-e,v);self.clause(-e,A[x])
    self.clause(e,-A[x],-v)
    options.append(e)
   self.clause(*options)
 def lexsym(self,groups,depth=64,firstsw=True,extra=0):
  if not depth:return
  masks=sorted(Z[1:],key=lambda x:(wt(x),x))
  def encode(pairs):
   prev=None
   for i,(l,r) in enumerate(pairs):
    head=[] if prev is None else [-prev]
    self.clause(*head,l,-r)
    if i+1==len(pairs):break
    z=self.new()
    self.clause(*head,l,r,z)
    self.clause(*head,-l,-r,z)
    prev=z
  for g in groups:
   for i,j in choose(g,2):
    if j>i+1 and not extra:continue
    cols=[]
    for x in masks:
     y=turn(x,i,j)
     if x<y:cols.extend([(A[x],A[y])for A in self.f])
    encode(cols[:depth])
  if firstsw:encode([(self.A[x],self.B[x])for x in masks][:depth])
 def fix(self,k=None,p=None,q=None,depth=20,extra=0,other=None):
  # p and q count exclusive singleton positions in A and B.
  if k is None:
   groups=[list(range(8))]
   if p is not None:
    assert p+q<=8
    groups=[list(range(p)),list(range(p,p+q)),list(range(p+q,8))]
    for i in range(8):
     self.clause((1 if (i<p or i>=p+q) else -1)*self.A[1<<i])
     self.clause((1 if i>=p else -1)*self.B[1<<i])
   self.lexsym(groups,depth,p is None or p==q==0,extra)
   return
  self.clause(self.A[(1<<k)-1])
  for x in Z:
   if wt(x)>k:self.clause(-self.A[x])
   if wt(x)>(k if other is None else other):self.clause(-self.B[x])
  low=list(range(k));hi=list(range(k,8))
  groups=[low,hi]
  if p is not None:
   assert 0<=p<=k # number of overlap chosen between A prefix and B suffix
   self.clause(self.B[((1<<p)-1)|(U^((1<<k)-1))])
   groups=[low[:p],low[p:],hi]
   if q:
    for z in subsets((1<<k)-1):
     if wt(z)<p:self.clause(-self.B[z|(U^((1<<k)-1))])
  self.lexsym(groups,depth,False,extra)
 def init(self,k=None,p=None,q=None,exact=1,compact=1,both=0,depth=20,extra=1,other=None):
  self.base(exact);self.fix(k,p,q,depth,extra,other)
  self.partner(0,compact,k or 8)
  if both:self.partner(1,compact,k or 8)
  return self
 def dump(self,f):
  f.write(f"p cnf {self.n} {len(self.cl)}\n")
  for c in self.cl:f.write(' '.join(map(str,c))+' 0\n')
 def solve(self,sec=10,seed=0,opts=(),out=None):
  with tempfile.NamedTemporaryFile(mode='w+')as f:
   self.dump(f);f.flush()
   start=time.perf_counter()
   try:rc=sp.run([solver,'--seed='+str(seed),*opts,f.name],stdout=sp.PIPE,text=True,timeout=sec)
   except sp.TimeoutExpired:return 'time'
   duration=time.perf_counter()-start
   if rc.returncode==20:return ('no',round(duration,3))
   if rc.returncode!=10:raise Exception(rc.stdout[-200:])
   val={int(i) for u in rc.stdout.splitlines() if u.startswith('v ') for i in u.split()[1:] if 0<int(i)}
   a,b=[[i for i in Z if arr[i]in val]for arr in self.f]
   for A in [a,b]:assert all(len({x&t for x in A})<8 for t in T)
   assert len({x|y for x in a for y in b})==N
   if out:Path(out).write_text(' '.join(map(str,a))+'\n'+' '.join(map(str,b))+'\n')
   return 'yes',duration,a,b
if __name__=="__main__":
 for k,p,q in [(None,0,0),(8,None,None),(4,None,None),(5,None,None),(6,None,None),(7,None,None),(None,None,None)]:
  c=Cube().init(k,p,q)
  print(k,p,q,c.n,len(c.cl),c.solve(10,out="solved82.dat"),flush=True)
  if Path("solved82.dat").exists():break

