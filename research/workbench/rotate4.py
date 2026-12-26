from collections import Counter,defaultdict
from itertools import product,combinations,permutations
from functools import lru_cache
import sys,time,random
sys.path.insert(0,"project/search")
import construct,private_input as pi
def omit(w,i):return w[:i]+w[i+1:]
def variants(N=4,case='all'):
 if case=='all':return tuple(permutations(range(N),2))
 if case=='split':return tuple(product(range(N//2),range(N//2,N)))
 return tuple(case)
def uncover(w):
 return tuple(None if t is None else t[0] for t in w),tuple(None if t is None else t[1] for t in w)
def remap(w,p,I,N):
 return tuple((i-N+2,w[i-N+2])if i>=N else (j,w[j]) if i in p and w[j:=p.index(i)] else None for i in I)
def fullslots(r):
 return {w for w in r if w[0]*w[1]}
def raw(F,r):
 return [tuple(frozenset({0,x}if j<2 else {x})for j,x in enumerate(w))for w in sorted(F)if w[r]==0]
def blocks(F):
 return tuple(raw(F,r)for r in range(2))
def visible(blocks):
 return [tuple(frozenset(g[i])for i in range(len(g)))for g in blocks]
def readset(R):
 @lru_cache(None)
 def mask(row):
  m0=m1=0
  for s in row:
   if s is None:continue
   j,x=s
   m0|=sum(1<<l for l,u in enumerate(R[0])if x not in u[j])
   m1|=sum(1<<l for l,u in enumerate(R[1])if x not in u[j])
  return m0,m1
 return mask
def pop(x):return x.bit_count()
def analyze(F,I,R,P=None,N=4,extra=None,data=False):
 if P is None:P=variants(N)
 mask=readset(R)
 S={(remap(w,p,I,N),p)for p in P for w in F}
 assert len(R[0])and len(R[1])
 allR=tuple((1<<len(z))-1 for z in R)
 # symmetrize unused physical positions (optional)
 g=defaultdict(list)
 extra=extra or (lambda w:set())
 @lru_cache(None)
 def aut(w):return extra(w)
 @lru_cache(None)
 def specs(key):
  const=mask(key)
  return tuple(x&~y for x,y in zip(allR,const))
 def canon(p,M):return tuple(None if m else x for m,x in zip(M,p))
 for w,p in S:
  for i,t in enumerate(w):
   v=omit(w,i);M=specs(v)
   key=i,v,canon(p,M)
   responsive=tuple(bool(m&b)for m,b in zip(M,mask((t,))))
   if i in aut(w) or any(c and pop(m)>1 for c,m in zip(responsive,M)):
    g[key].append((w,p,None))
   else:
    code=(t,tuple(a if c else None for c,a in zip(responsive,p)))
    g[key].append((w,p,code))
 if data:return S,g
 levels=[]
 while S:
  out=set()
  for a in g.values():
   first=False;ok=False
   for w,p,c in a:
    if (w,p) not in S:continue
    if c is None:ok=True;break
    if first is False:first=c
    elif c!=first:ok=True;break
   if not ok and first is not False:out.update((w,p)for w,p,c in a)
  if not out:break
  levels.append(len(S))
  S.difference_update(out)
 return S,levels+[len(S)]
def expand(F,R,P=None,N=4):
 H=set()
 if P is None:P=variants(N)
 for u,v in product(product(range(N),repeat=len(R[0])),product(range(N),repeat=len(R[1]))):
  p=sum(u)%N,sum(v)%N
  if p not in P:continue
  rows={}
  for w in F:
   T=remap(w,p,range(N+len(w)-2),N)
   out=[]
   for s in T:
    if s not in rows:
     if s is None:rows[s]=0
     else:
      i,x=s
      rows[s]=(s,tuple(a for g,a in zip(R[0]+R[1],u+v)if x not in g[i]))
    out.append(rows[s])
   H.add(tuple(out))
 return H
def extraf(n):
 def alt(row):
  ind=[i for i,t in enumerate(row)if t is not None]
  J,w=zip(*(row[i]for i in ind)) if ind else ((),())
  return {ind[k] for k in pi.flags(n,J,w)}
 return alt
def diagnose(n,R=None,P=None,F=None,N=4):
 F=F or pi.seed(n)
 if R is None:R=blocks(F)
 S=[]
 for I in [(0,N,N+1,N+2)]+[(0,1,N+i,N+j)for i,j in combinations(range(3),2)]:
  C,h=analyze(F,I,R,P,N,extraf(n) if n else None)
  print(n,I,len(R[0]),len(R[1]),h[:10],len(C),flush=True)
  S.append(len(C))
 return S
def check(trials=10):
 random.seed(132922)
 for t in range(trials):
  N=2 if t<6 else 3
  P=variants(N)
  F={w for w in product(range(2),repeat=5)if random.random()<.54}
  R=tuple([tuple(({0} if i<2 else set())|{x for x in [0,1] if random.random()<.5} for i in range(5))for _ in range(1+random.randrange(2))]for _ in [0,1])
  H=expand(F,R,P,N)
  for I in combinations(range(N+3),4):
   C,h=analyze(F,I,R,P,N)
   L=construct.peel(tuple(w[i]for i in I)for w in H)
   assert bool(C)==bool(L)
   assert {w for w,p in C}=={tuple(a[0]if a else None for a in w)for w in L}
 print("explicit ok",trials)
if __name__=='__main__':
 check()
 for n in [156,164]:
  diagnose(n)

