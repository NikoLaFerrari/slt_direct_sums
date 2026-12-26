from multi_test import *
def equiv(C,A):
 owner={};orbits={}
 for U in sorted(A):
  if U in owner:continue
  group=[U];owner[U]=U
  for X in group:
   for r,p in C:
    if p[X[0]]<0 or r in X:continue
    V=tuple(sorted(p[x] for x in X))
    if V not in owner:owner[V]=U;group.append(V)
  orbits[U]=set(group)
 return orbits
def attempt(C,n,T,cap=40,limit=35,verbose=False):
 A,comp,marks=graph(C,n,T)
 eq=equiv(C,A);K=len(eq)
 best=[0];stats=Counter()
 def rec(net,R,conds):
  if not R:return net,conds
  opts=[]
  for U in eq:
   if U not in R:continue
   for j in U:
    m=marks[comp[U,j]]
    if any(v in R and w in R for v,w in m):continue
    opts.append((int(bool(m)),U,j))
  random.shuffle(opts);opts.sort(key=lambda t:(t[0],-len(eq[t[1]])))
  tried=set()
  for _,U,j in opts:
   if stats['calls']>=cap:return
   k=comp[U,j]
   if k in tried:continue
   tried.add(k)
   group=eq[U];K2=set(group)
   # Every surviving input set reachable through a triple has
   # the same projected value if the assumed move fails.
   for Y in R:
    if any(comp[Y,y]==k for y in Y):K2.add(Y)
   assert all(not(eq[Y]&K2)or eq[Y].issubset(K2) for Y in eq)
   nxt=[(U,j,R)]+conds
   stats['calls']+=1
   b=net.copy()
   try:b.guard(nxt,limit)
   except Overflow:
    stats['overflow']+=1
    continue
   except Conflict:
    stats['conflict']+=1
    continue
   done=len(A)-len(R)+len(K2)
   if done>best[0]:
    best[0]=done
    if verbose:print(' depth',len(nxt),done,b.sizes(),[(v,i,len(S))for v,i,S in nxt[:2]],flush=True)
   t=rec(b,R-K2,nxt)
   if t:return t
  stats['dead']+=1
 ans=rec(MNet(C),A,[])
 return ans,best[0],K,stats
def saved(filename):
 for line in open(filename):
  if not line.startswith("open"):continue
  p,j=line.split()[1:3]
  yield p,int(j),open(p).read().splitlines()[int(j)]
if __name__=="__main__":
 random.seed(5513)
 for index,(p,j,line)in enumerate(saved(sys.argv[1])):
  C,n,T=readmulti(line);start=time.monotonic()
  v,r,K,st=attempt(C,n,T,int(sys.argv[2]),int(sys.argv[3]))
  print(index,p,j,K,r,dict(st),round(time.monotonic()-start,2),flush=True)
  if v:
   print("FOUND",index,v[0].sizes(),flush=True)
   Path('feas-'+str(index)+'.json').write_text(json.dumps((line,v[0].C,v[0].E,v[0].V,[(X,i,list(R))for X,i,R in v[1]])))

