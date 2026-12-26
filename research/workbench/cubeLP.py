from collections import Counter
from functools import lru_cache
from math import comb
import sys
import warnings

class E(dict):
 def __init__(self,val=0):
  if isinstance(val,int):
   if val:self[None]=val
  else:super().__init__(val)
 def __add__(self,w):
  y=E(self)
  if isinstance(w,int):w=E(w)
  for a,b in w.items():
   v=y.get(a,0)+b
   if v:y[a]=v
   elif a in y:del y[a]
  return y
 def __neg__(self):return self*(-1)
 def __sub__(self,w):return self+(-w)
 def __rsub__(self,w):return -self+w
 def __mul__(self,s):
  assert isinstance(s,int)
  return E({a:b*s for a,b in self.items()}) if s else E()
 __rmul__=__mul__
 __radd__=__add__
 def __call__(self,w):return sum(val*(w[a] if a!=None else 1) for a,val in self.items())

class LP:
 def __init__(self):
  self.v={};self.V=[];self.rows=[];self.names=[]
 def x(self,*name):
  if name not in self.v:
   self.v[name]=len(self.V); self.V.append(name)
  return E({self.v[name]:1})
 def le(self,a,b,*s):
  e=E(a)-b
  if e:self.rows.append(e); self.names.append(s)
 def eq(self,a,b,*s):
  self.le(a,b,*s,'+');self.le(b,a,*s,'-')
 def numpy(self):
  import numpy as np
  from scipy.sparse import coo_matrix
  i,j,z=zip(*((i,j,a) for i,r in enumerate(self.rows) for j,a in r.items() if j!=None))
  m=coo_matrix((z,(i,j)),shape=(len(self.rows),len(self.V)),dtype=float).tocsr()
  b=np.array([-r.get(None,0) for r in self.rows])
  return m,b
 def solve(self,f=E(),dual=0):
  import numpy as np
  from scipy.optimize import linprog
  from scipy.sparse import vstack
  warnings.filterwarnings('ignore',message='Unrecognized options detected.*')
  m,b=self.numpy()
  if dual:
   ms=-vstack((m.T,-b.reshape(1,-1))).tocsr()
   bs=np.zeros(ms.shape[0]);bs[-1]=-1
   # Ax<=b, exact infeasibility if yA>=0, yb<=-1
   return linprog(np.ones(len(b)),A_ub=ms,b_ub=bs,method='highs',options={'threads':1})
  return linprog([f.get(i,0) for i in range(len(self.V))],A_ub=m,b_ub=b,method='highs',options={'threads':1})

@lru_cache(None)
def signatures(b):
 bits=range(b)
 q=1<<b
 monoms=sorted(range(q),key=lambda j:(j.bit_count(),j))
 col={j:sum(1<<w for w in range(q) if w&j==j) for j in monoms}
 edges=[[1<<(w^(1<<i)) for i in bits] for w in range(q)]
 tab={}
 for mask in range(1,1<<q):
  if b==4 and mask+1==1<<q:continue
  mat={};z=[0]*4
  for j in monoms:
   v=col[j]&mask
   while v:
    p=v.bit_length()
    if p not in mat:
     mat[p]=v; z[j.bit_count()]+=1; break
    v^=mat[p]
  a=[0]*(b+1)
  at=[[0]*b for _ in range(b+1)]
  for w in range(q):
   if mask>>w&1:
    ii=[i for i in bits if edges[w][i]&mask]
    a[len(ii)]+=1
    for i in ii:at[len(ii)][i]+=1
  assert sum(a)==sum(z)
  tab.setdefault((tuple(a),tuple(z),tuple(tuple(sorted(t)) for t in at)),mask)
 return tab

def model(t,mode=0):
 b=8-t
 lp=LP();x,le,eq=lp.x,lp.le,lp.eq
 sig=signatures(b)
 KS=range(t+1);JS=range(min(3,b)+1);DS=range(4)
 def g(j,d):return x('g',j,d) if 0<=d<=3-j and d<=t and j in JS else E()
 def h(k,d,j=0):return x('h',k,d,j) if 0<=d<=3-j and d<=k and j in JS else E()
 def M(r,l):return x('M',r,l) if 0<=l<=3-r<=b else E()
 def C(k):return x('C',k) if 5-b<=k<=5 else E()
 def U(k):return x('U',k) if 0<=k<t else E()
 def L(k):return x('L',k) if k>0 else E()
 def I(k):return x('I',k) if k>0 else E()
 def A(k):return x('A',k)
 def N(k):return x('N',k)
 def sf(k,f):return sum((f(a,z,at)*x('V',k,m) for (a,z,at),m in sig.items()),E())
 eq(g(0,0),1,'connected constant')
 eq(g(0,1),2*t,'connected degree')
 if b: eq(g(1,0),b,'bit edges')
 for j in JS:
  for d in DS:
   if d==0:le(g(j,d),comb(b,j),'g cap',j)
   if d:le(d*g(j,d),2*(t+1-d)*g(j,d-1),'g d',j,d)
   if j:le(j*g(j,d),(b+1-j)*g(j-1,d),'g j',j,d)
  eq(sum(h(k,d,j) for k in KS for d in DS),sum(g(j,d) for d in DS),'size',j)
  for p in range(1,4-j):
   hh=sum(h(k,d,j) for d in range(p,4-j) for k in KS)
   le(hh,sum(g(j,d) for d in range(p,4-j)),'quot g',j,p)
   le(hh,comb(b,j)*sum(comb(t,d)*sum(comb(d,i) for i in range(p,d+1)) for d in range(p,4-j)),'quot',j,p)
 for k in KS:
  if 2*k<t:eq(h(k,0),h(t-k,0),'complement',k)
  for j in JS:
   eq(sum(h(k,d,j) for d in DS),sf(k,lambda a,z,at:z[j]),'slices',k,j)
   le(h(k,0,j),comb(t,k)*comb(b,j),'h cap',k,j)
   for d in DS:
    if d:le(d*h(k,d,j),(k+1-d)*h(k,d-1,j),'h d',k,j,d)
    if j:le(j*h(k,d,j),(b+1-j)*h(k,d,j-1),'h j',k,j,d)
  eq(N(k),sf(k,lambda a,z,at:sum(a)),'N',k)
  eq(A(k),sf(k,lambda a,z,at:sum(i*v for i,v in enumerate(a))),'A',k)
  le(A(k),2*sum(j*h(k,d,j) for j in JS for d in DS),'bit alg',k)
  le(I(k),sum(d*h(k,d,j) for j in JS for d in DS),'sign alg',k)
  eq(U(k-1),k*N(k)-2*I(k)+L(k),'up',k)
  le(L(k),I(k),'lines',k)
  le(U(k),(t-k)*(N(k)-C(k)),'nocrit',k)
  le(sf(k,lambda a,z,at:sum(max(0,6-i-k)*v for i,v in enumerate(a))),U(k)+C(k),'moves',k)
  le(sf(k,lambda a,z,at:sum(max(0,6-i-t)*v for i,v in enumerate(a))),C(k),'forced crit',k)
  if 5-b<=k<=5:
   r=t-k; s=3-r;i=5-k
   assert i==b-s
   for l in range(s+1):
    for d in range(r+1):
     le(comb(r,d)*M(r,l),h(r,d,l),'cube',r,d,l)
    if l:
     le(l*M(r,l),(b+1-l)*M(r,l-1),'cube down',r,l)
     le((1+s-l)*M(r,l-1),l*M(r,l),'cube up',r,l)
   le(M(r,s),C(k),'represented',r)
   le(C(k),sf(k,lambda a,z,at:a[i]),'crit',k)
   for w in sorted({a[i] for a,z,at in sig if a[i]}):
    e=sf(k,lambda a,z,at:max(0,a[i]-w))
    for l in range(1,min(4,k+1)+1):
     H=sum(h(k,d) for d in range(l,4))
     B=sum(comb(k,d) for d in range(l))
     le(C(k),e+w*(H+B*M(r,0)),'crit cap',k,w,l)
   if i:
    for w in sorted({v for a,z,at in sig for v in at[i] if v}):
     e=sf(k,lambda a,z,at:sum(max(0,v-w) for v in at[i]))
     for l in range(1,min(3,k+1)+1):
      H=sum(h(k,d,1) for d in range(l,3))
      B=sum(comb(k,d) for d in range(l))
      for typ,cap in enumerate((i*M(r,s),b*M(r,0))):
       le(i*C(k),e+w*(H+B*cap),'crit bit',k,w,l,typ)
 le(sum(k*N(k)+U(k)+L(k) for k in KS),2*sum(d*g(j,d) for j in JS for d in DS),'alg')
 return lp,locals()
def tryit(t,mode=0,verbose=True):
 lp,q=model(t,mode)
 KS=q['KS'];x=lp.x
 f=sum(q['N'](k) for k in KS)
 res=lp.solve(f)
 print('t',t,'sig',len(q['sig']),len(lp.V),len(lp.rows),'min size',res.fun,res.message[:13])
 if not res.success:
  if verbose:
   y=lp.solve(dual=1).x
   if y is not None:print('dual',sum(v>1e-8 for v in y),[(s,round(v,5)) for v,s in zip(y,lp.names) if v>1e-8])
  return
 if verbose:
  for k in KS:
   print(k,' '.join(f'{v}={q[v](k)(res.x):.2f}' for v in 'NACULI'),[(s[2:],round(res.x[i],2)) for s,i in lp.v.items() if len(s)>1 and s[1]==k and s[0] in ('V','M','h') and res.x[i]>1e-5])
  print('g',[(s[1:],round(res.x[i],2)) for s,i in lp.v.items() if s[0]=='g' and res.x[i]>1e-5])
if __name__=='__main__':
 for t in map(int,sys.argv[1:]): tryit(t,verbose=True)
