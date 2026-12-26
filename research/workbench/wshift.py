from quicksolver import *
def gen(m):
 return [(i,j,(i-j)%m)for i,j in product(range(m),repeat=2)]
def rules(T,d=0):
 A=defaultdict(list)
 for r,v in T.items():
  for i,t in enumerate(r[:3]):A[i,t,r[3:]].append(v)
  if len(r)>3:A[4,r[:3]].append(v)
 return {r:[tuple(t for t in a if v!=t)for a in ([A[i,t,r[3:]]for i,t in enumerate(r[:3])]+([A[4,r[:3]]]if len(r)>3 else []))]for r,v in T.items()}
def peel0(T,D,P):
 while P:
  W={v for v in P if all(any(y in P for y in N)for N in D[v])}
  if len(W)==len(P):break
  P=W
 return P
def cut0(s,check,nums=1):
 msg=[]
 for k,T,D in check:
  W={v for v in T.values()if v in s.v}
  Z=peel0(T,D,W)
  if not Z:continue
  msg.append((k,len(Z)))
  for j in range(nums):
   m=Z;L=list(Z);random.shuffle(L)
   for v in L:
    if v in m and (p:=peel0(T,D,m-{v})):m=p
   s.add(*(-v for v in m))
 return msg
def one(s,N):
 v=s.var();s.add(-v,*N)
 for x in N:s.add(-x,v)
 return v
def exact(s,N):
 N=list(N)
 if len(N)==1:return N[0]
 v=s.var(True)
 for h in N:s.add(-h,v)
 s.add(-v,*N)
 return v
def force(s,v,N):
 s.add(-v,*N)
def make(s,Ds,T,kind,n=0,mode=""):
 D={T[r]:z for r,z in (rules(T)if len(next(iter(T)))==4 else maskaxes(T)).items()}
 assert len(D)==len(T)
 Ds.append((kind,T,D))
 left=list(T.values()); flags=[]
 for i in range(max(n,1)):
  nxt={}
  for r,u in T.items():
   z=left[len(nxt)]
   C=[]
   if n>i+1:
    p=s.var();nxt[u]=p;s.add(-p,z);C.append(p)
   else:nxt[u]=0
   for j,N in enumerate(D[u]):
    if i==0:
     if (kind>=3 and (r[-1]!=0 or j==3))or(kind<3 and (0 not in r[1:] or j!=0)):continue
    tmp=s.var();s.add(-tmp,z)
    for t in N:s.add(-tmp,-lives[t]if i else -t)
    flags.append(tmp);C.append(tmp)
   if n:s.add(-z,*C)
  if i==0:s.add(*flags)
  lives=nxt;left=list(nxt.values())
def even(s,L):
 m=L[0]
 for x in L[1:-1]:
  y=s.var()
  s.add(-x,-m,-y);s.add(x,m,-y);s.add(-x,m,y);s.add(x,-m,y)
  m=y
 s.add(-m,L[-1]);s.add(m,-L[-1])
def task(q,a,b,mode='cp',n=0,tries=100,cap=30000):
 s=Sat();P=gen(q)
 grid=list(product(range(a+1),range(b+1)))
 V={r+e:s.var(True) for r,e in product(P,grid)}
 for u,v in V.items():s.phase(-v)
 X=[s.var(True) for j in P]
 yslots=[]
 for j,r in enumerate(P):
  roots=[]
  for x,y in grid:
   v=V[r+(x,y)];s.add(-v,X[j])
   if x*y:roots.append(v)
   for i in range(2):
    if i==0:L=[V[r+(k,y)]for k in range(a+1) if k!=x]
    else:L=[V[r+(x,k)]for k in range(b+1) if k!=y]
    s.add(-v,*L)
    if 'e'in mode and (x,y)[i]==0:even(s,[v,*L])
   for i,t in enumerate(r):
    if x*y or (i==2 and 'z'in mode):
     s.add(-v,*(V[w+(x,y)]for w in P if w!=r and w[i]==t))
  s.add(-X[j],*roots)
  if 'a'in mode:s.add(X[j])
 s.add(V[0,0,0,1,1])
 for i,N in enumerate([a,b]):
  for x in range(1,N+1):s.add(*(t for r,t in V.items() if r[i+3]==x))
 if 'h'in mode:
  for i in range(3):
   for j,r in enumerate(P):
    S=[X[k]for k,w in enumerate(P)if w!=r and w[i]==r[i]]
    # each nonempty line of sites has size at least 3 if even
    for z in S:s.add(-X[j],*(v for v in S if v!=z))
 Ds=[]
 for i in range(3):
  T={(t,x,y):exact(s,[V[r+(x,y)]for r in P if r[i]==t])for t in range(q)for x,y in grid}
  if 'c'in mode:forbid_box(s,T)
  make(s,Ds,T,i,n,mode)
 for j,N in enumerate([a,b]):
  T={r+(t,):exact(s,[V[r+e]for e in grid if e[j]==t])for r in P for t in range(N+1)}
  make(s,Ds,T,3+j,n,mode)
  # Since every positive t-layer has all three moves, some t must be private.
  # Use a fixed private order for positive labels.
  if 'p' in mode:
   for u in range(2,N+1):
    flags=[]
    for r in P:
     f=s.var();flags.append(f)
     s.add(-f,T[r+(u,)])
     for j0 in range(1,u):s.add(-f,-T[r+(j0,)])
    s.add(*flags)
 if 'd'in mode:
  for i in range(3):
   T=Ds[i][1]
   f=[]
   for r in P:
    vals=[V[r+(x,y)] for x,y in grid if x*y]
    f.append(exact(s,vals))
 print('start',q,a,b,mode,n,s.n,s.m,s.elapsed(),flush=True)
 for step in range(tries):
  st=s.solve(cap)
  if st!=10:print('end',step,st,s.elapsed(),flush=True);return
  violations=cut0(s,Ds,4)
  if step%5==0:print("step",step,violations,s.elapsed(),flush=True)
  if not violations:
   U=[r for r,z in V.items()if z in s.v]
   H=[(i,(i+j)%q,(i+k)%q,x,y)for j,k,r,x,y in U for i in range(q)]
   print("FOUND",q,a,b,mode,n,len(U),construct.dimension(H),s.elapsed(),flush=True)
   Path('wshift-'+str(q)+'-'+str(a)+'-'+str(b)+mode+'.json').write_text(json.dumps(U))
   return U
if __name__=="__main__":
 task(*map(int,sys.argv[1:4]),sys.argv[4],*map(int,sys.argv[5:]))

