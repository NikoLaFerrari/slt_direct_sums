from arbsparse import Sat
from marklift_role import *
from pathlib import Path
import json
from itertools import permutations
def space(n,q,guard,values,same,F):
 H,B,h=marks(n,guard,values,same,F=F,q=q)
 return B
def axes(F,S=None,positive=False):
 if S is None:S=((0,4,5,6),(0,1,4,5),(0,1,4,6),(0,1,5,6))
 L=[defaultdict(set)for j in S]
 for t,e in F.items():
  w,m=demix(t)
  for p in permutations(range(4),2):
   v=[(10,0),(10,0)]+[(r,w[r],p[k-1]if k else -1,k) for r,k in zip(ABC,m)]
   for j in [0,1]:
    if p[j]<2:v[p[j]]=(j+2,w[j+2])
   v=tuple(v)
   for i,J in enumerate(S):
    vals=tuple(v[j if j<2 else j-2]for j in J)
    if positive and any(c[0]>4 for c in vals):continue
    L[i][vals].add(e)
 return L
def all_flags(n,L):
 if not n:return {}
 d={}
 for v in L:
  J=[k for k,t in enumerate(v)if t[0]<5]
  c=flags(n,tuple(v[k][1] for k in J),tuple(v[k][0]for k in J))
  if c:d[v]={J[s] for s in c}
 return d
def peel(H,A):
 S=set(H)
 if not S:return set()
 while S:
  prev=len(S)
  for i in range(len(next(iter(S)))):
   c=Counter(omit(w,i)for w in S)
   S={w for w in S if c[omit(w,i)]>=2 or (w in A and i in A[w])}
   if not S:break
  if len(S)==prev:break
 return S
def trimsmall(S,A,lim=1):
 if not S:return set()
 n=0
 while n<lim:
  V=list(S);random.shuffle(V)
  for v in V:
   if v in S:
    P=peel(S-{v},A)
    if P:S=P
  n+=1
 return S
def slice_thin(S,A,tries=3):
 if not S:return set()
 V=set(S)
 for q in range(tries):
  keep=list(S);random.shuffle(keep)
  for it in range(2,10):
   m=2**it;n=(len(keep)+m-1)//m
   if n<3:break
   for k in range(0,len(keep),n):
    R=peel(S-set(keep[k:k+n]),A)
    if R:S=R
   if len(S)<80:break
  Q=trimsmall(S,A)
  if len(Q)<len(V):V=Q
  S=V
  if len(S)<=16:break
 return V
def make_solver(B,n,q,same,full=False,solver=None):
 s=solver or Sat()
 L=list(B);random.shuffle(L)
 R={t:s.var(True) for t in L}
 s.add(*R.values())
 E={w:flags(n,w,range(5))if q==1 and n else set() for w,m in B.values()}
 buckets=defaultdict(list)
 groups=defaultdict(list)
 for t,(w,m)in B.items():
  for i in range(5):buckets[i,omit(t,i)].append(t)
  groups[w].append(R[t])
 for t,(w,m)in B.items():
  j=masks(w,m)
  for i in range(5):
   if j>>i&1 and i not in E[w]:
    L=buckets[i,omit(t,i)]
    s.add(-R[t],*(R[r] for r in L if r!=t and (not same or B[r][0][i]!=w[i])))
 if full:
  for G in groups.values():s.add(*G)
 return s,R
def paxtest(n=156,q=1,guard=guard,values=(3,3,1),same=True,full=False,F=None,lim=500,attempts=20000,positive=False,save=''):
 B=space(n,q,guard,values,same,F)
 if not B:print('empty');return
 s,R=make_solver(B,n,q,same,full)
 L=axes(R,positive=positive)
 fs=[all_flags(n,T) if q==1 else {} for T in L]
 codes=[]
 for T,A in zip(L,fs):
  keys={}
  L1={}
  for k,G in T.items():
   h=tuple(sorted(G))
   if h not in keys:
    keys[h]=s.any(h);s.add(keys[h],-keys[h])
   L1[k]=keys[h]
  codes.append(L1)
 print('start',n,values,same,full,positive,len(B),[len(t)for t in L],s.n,s.m,s.elapsed(),flush=True)
 start=time.time()
 for j in range(lim):
  if s.solve(attempts)!=10:
   print('end',n,j,s.status,s.elapsed(),flush=True);return
  used={t for t,v in R.items() if v in s.v}
  out=[]
  for T,A in zip(codes,fs):
   K=peel({t for t,h in T.items() if h in s.v},A)
   if K:
    ids=[k for k in K if all(c[0]!=10 for c in k)]
    k=peel(ids,A) or K
    if len(k)>400:
     # test single assignments, selected independently for each orientation
     u=next(iter(k))
     J=tuple(c[0]for c in u)
     Y=peel({v for v in k if tuple(c[0]for c in v)==J},A)
     if Y:k=Y
    best=99999
    for _ in range(1+(len(k)<170)):
     Q=slice_thin(k,A,1)
     s.add(*{-T[x] for x in Q});best=min(best,len(Q))
    out.append((len(K),best))
   else:out.append((0,0))
  if j%10==0 or not any(a for a,b in out):print('step',n,j,len(used),out,s.elapsed(),flush=True)
  if not any(a for a,b in out):
   print('found',len(used),s.elapsed(),flush=True)
   if save:Path(save).write_text(json.dumps(sorted(B[t]for t in used)))
   return used
 if lim:print('limit',n,j,s.elapsed(),flush=True)
if __name__=="__main__":
 for n in [156,164]:
  for m in ((3,3,1),(3,3,3)):
   for same in [True,False]:paxtest(n,values=m,same=same,lim=30,attempts=10000)

