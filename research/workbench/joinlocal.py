from seedio import *
import itertools
from functools import lru_cache

def setup(V,k):
 # All rows put missing index last.
 wset={w[:k+2]+w[k+3:]+(w[k+2],) for w in V}
 table={}
 for a,b,x,y,z in wset:
  if x and y and not z:
   table[x,y]=table.get((x,y),0)|(1<<(3*a+b))
 return wset,table

def mods(t):
 s=0;bad=0;iso=0
 for a,b in product(range(3),repeat=2):
  b0=1<<(3*a+b)
  if t&b0:
   d1=bool(t&(7<<(3*a))&~b0)
   d2=bool(t&(73<<b)&~b0)
   if not(d1 and d2):bad|=b0
   if not(d1 or d2):iso|=b0
 return bad,iso
def relabel(p,q,s):
 r=0
 for i in construct.indices(s):r|=1<<(p[i//3]*6+q[i%3])
 return r
@lru_cache(None)
def options(seq):
 m=set(seq)
 def build(i,s):
  if i==3:
   yield s;return
  for x in range(3):
   if x not in s:yield from build(i+1,s+(x,))
  if i not in m:yield from build(i+1,s+(3+i,))
 return list(build(0,()))
@lru_cache(None)
def ok(m,n):
 p=m|n;both=m&n
 for i in construct.indices(p):
  s=p&~(1<<i)
  a=bool(s&(63<<(6*(i//6))))
  b=bool(s&(1090785345<<(i%6))) # 6 ones at spacing 6
  if int(a)+b+bool(both&(1<<i))<2:return False
 return True
def moves(d):
 return tuple(set(z-1 for t,r in d.items() if mods(r)[0] for z in [t[i]])for i in [0,1])
def tagset(d):
 a=set();b=set()
 for r in d.values():
  x,y=mods(r)
  a.update(i//3 for i in construct.indices(x))
  b.update(i%3 for i in construct.indices(x))
 return tuple(sorted(a)),tuple(sorted(b))
def possible(X,Y):
 s,t=moves(X);u,v=moves(Y)
 A={(x-1,y-1):relabel(range(3),range(3),r)for (x,y),r in X.items()}
 for P,Q in product(options(()),repeat=2):
  if not any(i<3 for i in P) or not any(i<3 for i in Q):continue
  # Each shared pair of tag alphabets must cover all boundary defects.
  if any(mods(r)[0] and (set(P).isdisjoint((i//3 for i in construct.indices(r))) and set(Q).isdisjoint((i%3 for i in construct.indices(r)))) for r in X.values()):continue
  B={(x-1,y-1):relabel(P,Q,r)for (x,y),r in Y.items()}
  for R in options(tuple(sorted(u))):
   if not s<=set(R):continue
   cand=[k for k in options(tuple(sorted(v))) if t<=set(k)]
   for S in cand:
    if all(ok(A.get((R[i],S[j]),0),b)for (i,j),b in B.items()) and all(ok(a,B.get((R.index(i),S.index(j)),0)) if i in R and j in S else ok(a,0) for (i,j),a in A.items()):
     yield P,Q,R,S

def wedge(X,Y,g):
 P,Q,R,S=g
 F={(a,b,x,y,z,0) for a,b,x,y,z in X}
 F.update((P[a],Q[b],(R[x-1]+1) if x else 0,(S[y-1]+1) if y else 0,0,z) for a,b,x,y,z in Y)
 return F

def trial(V,U):
 for k,l in product(range(3),repeat=2):
  X,A=setup(V,k);Y,B=setup(U,l)
  for swap in range(2):
   if swap:
    Y={(a,b,y,x,z) for a,b,x,y,z in Y}
    B={(y,x):q for (x,y),q in B.items()}
   n,found=0,0
   for g in possible(A,B):
    n+=1
    F=wedge(X,Y,g)
    if not any(construct.projections(F,4)):
     found+=1;print("good",k,l,swap,g,flush=True)
     Path('joinlocal-found.json').write_text(json.dumps(sorted(F)))
     return
   print(k,l,swap,n,found,flush=True)
if __name__=="__main__":
 V,U=[decode(json.loads(open(p).read().splitlines()[-1]))for p in sys.argv[1:]]
 trial(V,U)
