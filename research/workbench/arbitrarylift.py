from glueprivate import *
def example(k=44):
 return decode(Path(f'rep5-344444-632765-{k}.out').read_text().splitlines()[-1])
def groupflags(S,gs):
 return [{j: {a for a in range(8)if a not in g[i]}for j,i in enumerate(S)}for g in gs]
def hasflags(w,GG):
 flags=set()
 for g in GG:
  covered=[j for j,t in enumerate(w)if t//2 in g[j]]
  if len(covered)==1:flags.add(covered[0])
 return flags
def variants(H,cap=None):
 for w in sorted(H):
  T=tuple(2*x for x in w)
  for b in product(*[range(2) if (j>1 or x) and (cap is None or j in cap) else (0,) for j,x in enumerate(w)]):
   yield w,tuple(x+t for x,t in zip(T,b))
def plain(t):return tuple(x//2 for x in t)
def flagsproj(s,H,gs,S):
 Q=defaultdict(list)
 for t,d in H.items():Q[project(t,S)].append(d)
 T={}
 for w,vals in Q.items():
  b=s.var(True);T[w]=b;s.phase(-b)
  s.add(-b,*vals)
  for d in vals:s.add(-d,b)
 GG=groupflags(S,gs)
 adj=maskaxes({w:w for w in T})
 A={w:[v for i,v in enumerate(axes) if i not in hasflags(w,GG)]for w,axes in adj.items()}
 return T,A
def peel_steps(R,A):
 count=0
 while R:
  changed={w for w in R if any(not any(v in R for v in ns) for ns in A[w])}
  if not changed:break
  R-=changed;count+=1
 return R,count
def fastcore(R,A):
 return peel_steps(R.copy(),A)[0]
def smallcore(R,A,base=()):
 avoid=set(base)
 order=list(R-avoid);random.shuffle(order)
 for w in order:
  if w in R:
   K=fastcore(R-{w},A)
   if K:R=K
 return R
def optimize(H,P,ids,extra,cap=None,base=True,limit=3000,start=0,mode=3):
 gs=list(portdata(H,[P[i]for i in ids]))
 GG=groupflags(tuple(range(5)),gs)
 s=Sat();V={};M=defaultdict(list)
 for w,t in variants(H,cap):
  v=s.var(True);V[t]=v;s.phase(-v)
  if base and all(x%2==0 for x in t):s.add(v)
  M[w].append(v)
  if extra&1:
   j={k for k,x in enumerate(t) if x%2}
   if len(j)==1 and (w,next(iter(j)))not in P:s.add(-v)
 for w,L in M.items():
  if not base:s.add(*L)
  if extra&2:
   # Only two lifts per base word
   prev=0
   for v in (L[1:]if base else L):
    if prev:s.add(-prev,-v);prev=s.any([prev,v])
    else:prev=v
 A=maskaxes(V)
 for w,v in V.items():
  flags=hasflags(w,GG)
  for i in moves(plain(w),mode):
   if i not in flags:s.add(-v,*A[w][i])
 tests=[flagsproj(s,V,gs,U)for U in combinations(range(5),4)]
 kept=[set(w for w in T if base and all(x%2==0 for x in w))for T,A in tests]
 print('init',len(H),len(P),len(gs),extra,cap,base,s.n,s.m,s.elapsed(),flush=True)
 for k in range(limit):
  if s.solve(25000)!=10:
   print('end',s.status,k,s.elapsed(),flush=True);s.close();return None
  errs=[]
  for j,(T,A) in enumerate(tests):
   K=fastcore({w for w,v in T.items()if v in s.v},A)
   if not K:continue
   n=len(K-kept[j]);m=n
   for r in range(2 if n<50 else 1):
    P0=smallcore(K,A,kept[j]) if n<92 else K
    out=P0-kept[j];s.add(*(-T[x]for x in out));m=min(m,len(out))
   errs.append((j,n,m))
  if k%100==0 or not errs:print('step',k,sum(v in s.v for v in V.values()),errs,s.elapsed(),flush=True)
  if not errs:
   R={w for w,v in V.items() if v in s.v};s.close()
   GG=[tuple({2*x+b for x in group for b in range(2)}for group in g)for g in gs]
   m=Packed(R);B=0
   for g in GG:B|=m.aut(g)
   assert m.valid(B)
   print('FOUND',len(R),len(GG),s.elapsed(),flush=True)
   return R,GG
 s.close()
def trial(k,indices=(),extra=0,cap=None,base=True,limit=1000):
 H=example(k);P=sorted(ports(H,3))
 ids=[j for j in range(len(P))if indices and j not in indices]
 if indices==():ids=[]
 ret=optimize(H,P,ids,extra,cap,base,limit)
 if ret:
  R,G=ret
  Path('v3p'+str(time.time_ns())+'.json').write_text(json.dumps((sorted(R),[[sorted(c)for c in g]for g in G])))
if __name__=="__main__":
 random.seed(1818)
 for i in sys.argv[1:]:
  k=int(i);P=sorted(ports(example(k),3))
  mid=[j for j,(w,d)in enumerate(P)if d==2 and w==(2,1,0,0,2)]
  alt=[j for j,(w,d)in enumerate(P)if w!=(2,1,0,0,2) and d in (2,3)]
  for indices in [mid,alt,mid+alt,()]:
   for extra in [3,0]:
    trial(k,indices,extra,limit=1450)

