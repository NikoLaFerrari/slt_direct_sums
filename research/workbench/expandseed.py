from seedio import *
import itertools
def augment(V,needed,keep='all',lim=120,verbose=False):
 opt=set()
 for w in V:
  opt.update(product([w[0]],[w[1]],*[(0,x) for x in w[2:]]))
 cand=sorted(opt)
 S=Sat()
 R={w:S.var(True) for w in cand}
 for w,v in R.items():
  if w in V and (keep=='all' or 0 not in w[2:]):S.add(v)
  elif 0 not in w[2:]:S.add(-v)
  else:S.phase(-v)
 neigh=maskaxes(R)
 for w,lines in neigh.items():
  for i,N in enumerate(lines):
   if i>=2 or min(w[2:])>0 or needed(w,i):
    S.add(-R[w],*N)
 Ts={}
 for keepaxes in combinations(range(5),4):
  T=table(S,R,keepaxes)
  Ts[keepaxes]=T
  # The thirteen positives remain unchanged. Single projected rows which
  # would immediately create a core can never be added.
  if keep=='all':
   TA={project(w,keepaxes)for w in V}
   for w,v in T.items():
    if w not in TA and construct.peel(TA|{w}):S.add(-v)
  else:
   forbid_box(S,T)
 for i in range(lim):
  s=S.solve(20000)
  if s!=10:
   if verbose:print('end',i,s,S.elapsed(),flush=True)
   S.close();return None
  violation=cut(S,Ts,1)
  if not violation:
   v={w for w,s in R.items() if s in S.v}
   S.close()
   if verbose:print('success',i,len(v),S.elapsed(),flush=True)
   return v
 S.close()
def run(V,p):
 policy=lambda w,i:w[2:].count(0)>=2
 for keep in ['all','positive']:
  Y=augment(V,policy,keep,verbose=True)
  if Y:
   Path(p+'-min2.json').write_text(json.dumps(sorted(Y)))
   stats(Y);return True
if __name__=="__main__":
 for source in sys.argv[1:]:
  print(source,flush=True)
  V=decode(json.loads(open(source).read().splitlines()[-1]))
  run(V,source[:-6])
