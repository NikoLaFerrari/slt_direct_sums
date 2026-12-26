from grdim import Cube,D,N,U,Path,wt,onebits,T,Z,choose,product
import sys
import time

def powers(p):
 v=tuple(range(len(p)))
 while True:
  v=tuple(p[i] for i in v)
  yield v
  if v==tuple(range(len(v))):break
def compose(x,p):
 return sum(1<<p[i]for i in range(D) if x>>i&1)
def orbitpart(p):
 d={}
 for v in Z:
  if v in d:continue
  orb=frozenset(compose(v,m)for m in powers(p))
  for x in orb:d[x]=min(orb)
 return d
def perm(ns):
 assert sum(ns)<=D
 n=0;p=list(range(D))
 for a in ns:
  p[n:n+a]=[*range(n+1,n+a),n];n+=a
 return tuple(p)
class OrbitCube(Cube):
 def init(self,p,both=1,all_single=1,swap=None,compact=0,cap=None):
  ranges=[orbitpart(p), orbitpart(p) if both else {i:i for i in Z}]
  self.n=0;self.f=[]
  for j,classes in enumerate(ranges):
   if j and swap:
    self.f.append([self.f[0][compose(x,swap)]for x in Z])
   else:
    values={m:self.new()for m in classes.values()}
    self.f.append([values[classes[x]]for x in Z])
  self.A,self.B=self.f;self.cl=[];self.mv={}
  for j,arr in enumerate(self.f):
   self.clause(arr[0])
   if all_single:
    for x in onebits(U): self.clause(arr[x])
   for t in T:
    if ranges[j][t]!=t:continue
    pat={s:self.new()for s in range(1,N) if s&t==s and wt(s)>=(2 if all_single else 1)}
    self.clause(*pat.values())
    for s,v in pat.items():
     for jx in set(arr[x]for x in Z if (x&t)==s):
      self.clause(-v,-jx)
  if both:
   self.clause(*set(self.A[x]for x in Z if wt(x)>=(D+1)//2))
  if cap:
   for x in Z:
    if wt(x)>cap:
     self.clause(-self.A[x]);self.clause(-self.B[x])
  # Dealias identical masks for some products
  def subm(x):
   t=x
   while t:
    yield t;t=(t-1)&x
   yield 0
  cached={}
  for s in Z[1:]:
   if both and ranges[0][s]!=s:continue
   opts={self.A[s],self.B[s]}
   for x in subm(s):
    if not x or x==s:continue
    b=tuple(sorted(set(self.B[s^u]for u in subm(x))))
    if self.B[s] in b:b=tuple(y for y in b if y!=self.B[s])
    if not b:continue
    pair=(self.A[x],b)
    if pair not in cached:
     e=cached[pair]=self.new()
     self.clause(-e,pair[0]);self.clause(-e,*b)
    opts.add(cached[pair])
   self.clause(*opts)
  return self
def trial(ns,mode,size,lim=6):
 p=perm(ns)
 if mode=='sw':
  swap=p
  p=tuple(p[i] for i in p)
 else:swap=None
 u=OrbitCube().init(p,both=mode!='a',all_single=size,swap=swap)
 out=f'sym{D}.dat'
 res=u.solve(lim,out=out)
 print(D,ns,mode,size,u.n,len(u.cl),res,flush=True)
 return res[0]=='yes'
if __name__=="__main__":
 if D==9:
  params=[[9],[3,3,3],[6,3],[3,3],[8],[7],[6,2],[5,4],[4,4],[4,2,2],[2,2,2,2],[2,2,2],[2,2],[3],[6],[5],[4],[2]]
 else:params=[[D],[4,4],[4,2,2],[2,2,2,2],[3,3],[2,2,2],[2,2]]
 for size in [1,0]:
  for ns in params:
   for mode in ['ab','sw']:
    if mode=='sw' and all(v%2 for v in ns):continue
    if trial(ns,mode,size):sys.exit()

