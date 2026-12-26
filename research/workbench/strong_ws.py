from wshift import *
def enforce(s,V,X,P,a,b,mode):
 # active interior graph and min degree
 A={(x,y):exact(s,[V[r+(x,y)]for r in P])for x,y in product(range(1,a+1),range(1,b+1))}
 for i,h in enumerate([a,b]):
  for u in range(1,h+1):
   L=[z for e,z in A.items()if e[i]==u]
   for v in L:s.add(*(z for z in L if z!=v))
 if 'b'in mode:
  # nonroot G a single Hamilton cycle. Ordering via imposed topology, no private order.
  for (x,y),z in A.items():s.add(z if y==x or y==x%a+1 else -z)
 def nor(x,y):
  u=s.var()
  s.add(-u,-x);s.add(-u,-y);s.add(x,y,u)
  return u
 # Every positive must have a layer where the first, second side does not contain zero.
 nozero={}
 for i,o in [(0,b),(1,a)]:
   for r in P:
    f=s.var()
    for j in range(o+1):
     v=V[r+((0,j)if not i else(j,0))]
     s.add(-f,-v)
    nozero[i,r]=f
 def And(x,y):
   h=s.var();s.add(-h,x);s.add(-h,y);return h
 for e,z in A.items():
  for i in [0,1]:
   s.add(-z,*(And(V[r+e],nozero[i,r])for r in P))
 for e,z in A.items():
  for f,t in A.items():
   if e==f:continue
   if 'd'in mode and e[0]!=f[0] and e[1]!=f[1]:continue
   s.add(-z,*(And(V[r+e],-V[r+f])for r in P))
 if 'r'in mode:
  # necessary Hall injection from sites to distinct interior edges
  Hall={}
  for k,r in enumerate(P):
   for e in A:
    h=s.var();s.add(-h,V[r+e]);Hall[r,e]=h
   s.add(-X[k],*(Hall[r,e]for e in A))
  for e in A:
   for r,t in combinations(P,2):s.add(-Hall[r,e],-Hall[t,e])
 if 'v'in mode:
  # Interior site vectors are distinct for even cycles
  for k,r in enumerate(P):
   for l,t in enumerate(P):
    if k>=l:continue
    D=[]
    for e in A:
     x=V[r+e];y=V[t+e]
     f=s.var();s.add(-f,x,y);s.add(-f,-x,-y);D.append(f)
    s.add(-X[k],-X[l],*D)
 return A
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
 A=enforce(s,V,X,P,a,b,mode)
 if "p"in mode:
  s.add(X[0])
  for x in range(1,a):
   for y in range(b+1):s.add(-V[0,0,0,x,y])
 else:s.add(V[0,0,0,1,1])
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

