from quicksolver import *
import switch_graphs as sw
import cycle_products as cp
def data(a):
 if a=='s':
  return sorted(sw.expand(sw.one_switch(),1))
 if a.startswith("m"):
  return list(cp.rows(int(a[1:])))
 if a=="p":
  return sorted(sw.one_switch())
 if a=="d":
  return [(i,(i+j)%3) for i in range(3)for j in range(2)]
 if a=="w":
  C=[('00','01','10','12','21','22'),('00','01','11','12','20','22'),('00','02','10','11','21','22')]
  return [((J[0],J[1],t),*(int(u[J.index(i)])if i in J else 0 for i in range(4)))for J in combinations(range(4),2)for t,layer in enumerate(C)for u in layer]
 return [tuple(r)for r in json.loads(next(Path('.').glob('rank2-'+a+'-*.json')).read_text())]
def cycles(E):
 E=set(E)
 L,R=defaultdict(set),defaultdict(set)
 for x,y in E:L[x].add(y);R[y].add(x)
 out=set()
 def rec(x,seenx,seeny,passed,root):
  for y in L[x]-seeny:
   for z in R[y]-(seenx-{root}):
    if z==x:continue
    links=passed|{(x,y),(z,y)}
    if z==root:out.add(frozenset(links));continue
    if z>root:rec(z,seenx|{z},seeny|{y},links,root)
 for x in L:rec(x,{x},set(),set(),x)
 return sorted(map(tuple,out),key=len)
def neg(s,C):
 v=s.var();s.add(-v,*C)
 for x in C:s.add(-x,v)
 return v
def rounds(s,T,num):
 V=T.copy()
 for rnd in range(num):
  N=maskaxes(V);W={}
  for k,z in V.items():
   r=s.var()
   for candidates in N[k]:
    a=s.var();s.add(-a,z)
    for t in candidates:s.add(-a,-t)
    W.setdefault(k,[]).append(a)
  U={}
  for k,z in V.items():
   if rnd+1<num:
    u=s.var();U[k]=u
    s.add(-u,z);s.add(-z,*W[k],u)
   else:s.add(-z,*W[k])
  V=U
def hy(data1,data2,mode="",round0=0,steps=25,maxconf=100000):
 X=data(data1);Y=data(data2)
 n=len(X[0]);m=len(Y[0])
 if n+m>8:return
 s=Sat()
 H={}
 for x,y in product(X,Y):
  if 's'in mode and y+x in H:
   H[x+y]=H[y+x]
   continue
  v=s.var(True);s.phase(-v)
  H[x+y]=v
 s.add(*H.values())
 if 'a'in mode:
  for x in X:s.add(*(H[x+y]for y in Y))
  for y in Y:s.add(*(H[x+y]for x in X))
 A=maskaxes(H)
 for w,v in H.items():
  ns=[N for N in A[w]if N]
  for bad in combinations(ns,max(len(ns)-4,0)):s.add(-v,*(u for N in bad for u in N))
 def cores(X):
  return [(J,P,cycles(P))for J,P in construct.projections(X,2)]
 Ts={}
 for (U,P,UU),(V,Q,VV)in product(cores(X),cores(Y)):
  if 's'in mode and V<U:continue
  S=U+tuple(n+j for j in V)
  cells=defaultdict(set)
  for w,z in H.items():
    u=project(w,S)
    if u[:2] in P and u[2:] in Q:cells[u].add(z)
  T={k:s.var(True) for k in cells}
  for k,v in T.items():
   for z in cells[k]:s.add(-z,v)
   s.add(-v,*cells[k])
  Ts[S]=T
  if 'p'in mode:presence(s,T)
  if 'c'in mode:
   for L in UU:
    for R in VV:s.add(*(-T[x+y]for x in L for y in R))
  if round0:rounds(s,T,round0)
 print('init',data1,data2,mode,round0,s.n,s.m,s.elapsed(),flush=True)
 for count in range(steps):
  status=s.solve(maxconf)
  if status!=10:print('end',status,count,s.elapsed(),flush=True);return
  W={w for w,v in H.items()if v in s.v}
  assert min(construct.active_counts(list(W)))>=5
  violated=cut(s,Ts,2)
  if not violated:
   print("FOUND",data1,data2,len(W),construct.active_counts(list(W)),s.elapsed(),flush=True)
   Path(f'hy-{data1}-{data2}.json').write_text(json.dumps(list(W)))
   assert construct.dimension(W)<=3
   return W
  print("step",count,len(violated),len(W),min(violated),max(violated),s.elapsed(),flush=True)
 s.close()
if __name__=="__main__":
 hy(*sys.argv[1:4],*map(int,sys.argv[4:]))

