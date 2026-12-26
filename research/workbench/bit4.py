from functools import lru_cache
from itertools import permutations, product, combinations
from collections import Counter
import os,sys,subprocess
from pathlib import Path
sys.path.insert(0,"project/search")
import search_ds as sd
from rank_budget import bound
from strengthen import ternary_prisms
from pure_support import cycles
from five_bit_search import lex_max

@lru_cache(None)
def orbits(k=4,mindeg=2):
 n=1<<k; bits=range(k)
 maps=[tuple(sum(1<<p[j] for j in bits if w>>j&1)^a for w in range(n)) for a in range(n) for p in permutations(bits)]
 found=set(); out={}
 for m in range(1,(1<<n)-1):
  if m in found:continue
  S=[w for w in range(n) if m>>w &1]
  deg=[sum(m>>(v^(1<<i))&1 for i in bits) for v in S]
  if min(deg)<mindeg:continue
  for f in maps:found.add(sum(1<<f[v] for v in S))
  z=[sum(len({w&j for w in S})==2**d for j in range(1,n) if j.bit_count()==d) for d in range(1,k+1)]
  out[m]=(len(S),*z,min(deg),sum(deg))
 return out

@lru_cache(None)
def boxes(q):return cycles(list(q))
def encode(path,kinds,mask,extra=0,opt=0):
 f=sd.Formula()
 add=f.add
 sizes=tuple(4 if k=="Q" else 3 for k in kinds)
 axes=tuple(range(3)); bits=tuple(range(4)); words=[w for w in range(16) if mask>>w&1]
 @lru_cache(None)
 def labels(ids):return tuple(product(*(range(sizes[i]) for i in ids)))
 tuples=labels(axes)
 row={(h,w):f.var() for w in words for h in tuples}
 @lru_cache(None)
 def dis(ls):
  if len(ls)==1:return ls[0]
  v=f.var()
  add(-v,*ls)
  for l in ls:add(v,-l)
  return v
 def some(xs):return dis(tuple(xs))
 def every(xs):return -some(-x for x in xs)
 def needs(v,xs,n):
  for part in combinations(xs,len(xs)-n+1 if len(xs)>=n else 0):
   add(-v,*part)
 @lru_cache(None)
 def un(ids,h,w):return some(row[g,w] for g in tuples if sd.projection(g,ids)==h)
 @lru_cache(None)
 def full(ids,h,group):
  J=sum(1<<i for i in group)
  return every(some(un(ids,h,w) for w in words if w&J==x) for x in range(16) if not x&~J)
 for w in words:
  add(un((),(),w))
  for h in tuples:
   v=row[h,w]
   moves=[]
   for i in axes:
    a=some(row[h[:i]+(s,)+h[i+1:],w] for s in range(sizes[i]) if s!=h[i])
    if kinds[i] in "QP" or kinds[i]=="T" and h[i]<2:add(-v,a)
    moves.append(a)
   nb=[row[h,w^1<<i] for i in bits if w^(1<<i) in words]
   needs(v,nb+moves,4);needs(v,nb,1)
   needs(un((),(),w),[some(un((i,),(a,),w) for a in range(sizes[i]) if a!=c) for i in axes for c in []],0)
 for i in axes:
  for a,b in combinations(range(sizes[i]),2):
   for j3 in combinations(bits,3):
    add(-full((i,),(a,),j3),-full((i,),(b,),j3))
 for ids in combinations(axes,2):
  for pair in combinations(bits,2):
   pr={h:full(ids,h,pair) for h in labels(ids)}
   for box in boxes(tuple(sizes[i] for i in ids)):add(*(-pr[h] for h in box))
 for i in bits:
  pr={h:full(axes,h,(i,)) for h in tuples}
  if max(sizes)==3:
   for box in ternary_prisms(sizes):add(*(-pr[h] for h in box))
  else:sd.forbid_pseudocube(f,pr,False)
 for pair in combinations(bits,2):
  bound(f,[full(axes,h,pair) for h in tuples],sum(sizes)-2)
 # Impose symmetry
 def sym(tr,perm=lambda w:w):
  a=[];b=[]
  for h,w in row:
   v1=row[h,w];v2=row[tr(h),perm(w)]
   if v1!=v2:
    a.append(v1);b.append(v2)
  if a:lex_max(f,zip(a,b),depth=80)
 for i in axes:
  for a,b in combinations(range(2 if kinds[i]=='T' else sizes[i]),2):
   sym(lambda h:h[:i]+(a if h[i]==b else b if h[i]==a else h[i],)+h[i+1:])
 for i,j in combinations(axes,2):
  if kinds[i]==kinds[j]:
   sym(lambda h:tuple(h[j] if k==i else h[i] if k==j else h[k] for k in axes))
 for a in range(16):
  for p in permutations(bits):
   if sum(v!=i for i,v in enumerate(p))>2:continue
   def mv(w):return a^sum(1<<p[i] for i in bits if w>>i&1)
   if all(mv(w) in words for w in words):sym(lambda h:h,mv)
 if opt:opt(f,sizes,row,labels,words,full,un,some,every)
 f.write(path)
 return row
def run(kinds,mask,t=3,pre='b4',opt=None,proof=False):
 dr=Path(pre);dr.mkdir(exist_ok=True)
 d=dr/(kinds+'-'+str(mask))
 path=Path(f'{d}.cnf')
 row=encode(path,kinds,mask,opt=opt)
 with open(f'{d}.out','w') as fout:
  cmd=['offline/solvers/cadical','-t',str(t),str(path)]
  if proof:cmd.append(f'{d}.raw')
  r=subprocess.run(cmd,stdout=fout,stderr=fout)
 sol=[]
 if r.returncode==10:
  z={int(v) for line in open(f'{d}.out') if line.startswith('v ') for v in line.split()[1:]}
  sol=[(h,w) for (h,w),v in row.items() if v in z]
  for ids in combinations(range(7),4):
   if sd.core(sd.projection(h+tuple(w>>i&1 for i in range(4)),ids) for h,w in sol):print('core!',ids)
 print(kinds,mask,orbits()[mask],r.returncode,len(sol),flush=True)
 return r.returncode,sol
if __name__=="__main__":
 orb=orbits()
 print(len(orb),Counter(v[3] for v in orb.values()),flush=True)
 for m in sorted(orb,key=lambda m:(orb[m][3],orb[m][0],m)):
  v=orb[m]
  if len(sys.argv)>1 and v[3]<=int(sys.argv[1]):run(sys.argv[2] if len(sys.argv)>2 else 'TTT',m,int(sys.argv[3]) if len(sys.argv)>3 else 3)
  elif len(sys.argv)==1:print(m,*v)
