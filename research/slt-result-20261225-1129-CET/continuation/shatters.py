from itertools import combinations
import os, subprocess as sub, sys, tempfile
from pathlib import Path
solver="/home/shin/Projects/slt_direct_sums/research/workbench/offline/solvers/cadical"
def subsets(s):
 u=s
 while u:
  yield u;u=(u-1)&s
 yield 0
def binom(n,k):
 return (sum(1<<j for j in c)for c in combinations(range(n),k))
def attempt(n,a,b,tm=1.5,full=False,seed=0):
 N=1<<n
 ctr=N
 c=[]
 for s in range(N):
  sets=[s^t for t in subsets(s) if t.bit_count()<=a]
  c.append([t+1 for t in sets])
 for s in binom(n,b+1):
  neg=[]
  for t in subsets(s):
   if t==0: continue
   ctr+=1;neg.append(ctr)
   for u in subsets((N-1)^s):
    c.append([-ctr,-(u|t)-1])
  c.append(neg)
 if full:c.append([N])
 # Symmetry of the first missing pattern
 init=N
 c.append([init+(1<<(b+1))-(1<<j)+1 for j in range(1,b+2)])
 with tempfile.NamedTemporaryFile(mode='w+') as f:
  print('p cnf',ctr,len(c),file=f)
  for q in c:print(*q,0,file=f)
  f.flush()
  try:rc=sub.run([solver,'--seed='+str(seed),f.name],stdout=sub.PIPE,text=True,timeout=tm)
  except sub.TimeoutExpired:return '-'
  if rc.returncode==20:return 'no'
  if rc.returncode!=10:raise Exception(rc.stdout)
  B={int(i)-1 for u in rc.stdout.splitlines() if u.startswith('v ') for i in u.split()[1:] if 0<int(i)<=N}
  assert not any(len({s&t for t in B})==1<<(b+1) for s in binom(n,b+1))
  assert len({s|t for s in B for t in range(N) if t.bit_count()<=a})==N
  Path(f'vc-{n}-{a}-{b}.dat').write_text(' '.join(map(str,sorted(B))))
  return len(B)
if __name__=='__main__':
 for b in range(1,7):
  for n in range(2*b+1,b+1,-1):
   if n>11:continue
   v=attempt(n,1,b)
   print(n,1,b,v,flush=True)
   if type(v)==int:break
