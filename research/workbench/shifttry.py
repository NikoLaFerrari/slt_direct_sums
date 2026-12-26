from wshift import *
def layers(s,check,T,desc,start=10):
 D={T[r]:z for r,z in (rules(T)if len(next(iter(T)))==4 else maskaxes(T)).items()}
 assert len(D)==len(T)
 check.append((desc,T,D))
 lives={t:t for t in D}
 for i in range(start):
  nxt={}
  for v in D:
   opts=[]
   if i+1<start:
    t=s.var()
    nxt[v]=t;s.add(-t,lives[v]);opts.append(t)
   for L in D[v]:
    w=s.var();s.add(-w,lives[v]);opts.append(w)
    for t in L:s.add(-w,-lives[t])
   s.add(-lives[v],*opts)
  lives=nxt
def tr(q,a,b,n=8,mode="t",cap=100000):
 s=Sat();P=gen(q)
 V={r+e:s.var(True) for r,e in product(P,product(range(a),range(b)))}
 A=maskaxes(V)
 for r,v in V.items():
  if 's' in mode:s.phase(-v)
  neigh=[list(A[r][3]),list(A[r][4])]
  for i,t in enumerate(r[:3]):
   ns=[V[w+r[3:]]for w in P if w!=r[:3] and w[i]==t]
   neigh.append(ns)
   if 't'in mode: 
    for x,y in combinations(ns,2):s.add(-v,-x,-y)
  for m,h in combinations(neigh,2):s.add(-v,*m,*h)
  if 'y'in mode:
   for l in neigh[2:]:s.add(-v,*l)
 s.add(V[0,0,0,0,0])
 for i,p in enumerate([a,b]):
  for x in range(p):s.add(*(t for r,t in V.items() if r[i+3]==x))
 Ds=[]
 for i in range(3):
  T={(t,x,y):exact(s,[V[r+(x,y)]for r in P if r[i]==t])for t in range(q)for x,y in product(range(a),range(b))}
  forbid_box(s,T)
  layers(s,Ds,T,i,n)
 for j,N in enumerate([a,b]):
  T={r+(t,):exact(s,[V[r+(t,y)]for y in range(b)]if j==0 else [V[r+(x,t)]for x in range(a)])for r in P for t in range(N)}
  layers(s,Ds,T,3+j,n)
 print("init",q,a,b,n,mode,s.n,s.m,s.elapsed(),flush=True)
 for iteration in range(30):
  ok=s.solve(cap)
  if ok!=10:print("end",ok,iteration,s.elapsed(),flush=True);return
  violations=cut0(s,Ds,5)
  if not violations:
   U=[r for r,z in V.items()if z in s.v]
   H=[(i,(i+j)%q,(i+k)%q,x,y)for j,k,r,x,y in U for i in range(q)]
   print("FOUND",q,a,b,mode,len(U),construct.dimension(H),construct.active_counts(H),s.elapsed(),flush=True)
   Path('shifttry-'+str(q)+'-'+str(a)+'-'+str(b)+mode+'.json').write_text(json.dumps(U))
   return U
if __name__=="__main__":
 q,a,b,n=map(int,sys.argv[1:5]);tr(q,a,b,n,*sys.argv[5:6],*map(int,sys.argv[6:]))

