from quicksolver import *
from math import gcd
base=[(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)]
def shapes(n,typ):
 if typ==0:return base
 if typ==1:return [(i,j)for i,j in product(range(n),repeat=2)if(i+j)%n<2]
 if typ==2:return [(i,j)for i,j in product(range(n),repeat=2)if(i-j)%n in [0,1]]
 if typ>=3:
  if typ==200:typ=2
  b=(typ+1)%n
  return [(0,0),(0,typ),(1,0),(1,b),(b,typ),(b,b)]
 if typ<0:
  return [(i*abs(typ)%n,j*abs(typ)%n)for i,j in base]
def torus(n,h=0):
 return [(j,(j+a)%n,(j+b)%n)for j in range(n)for a,b in shapes(n,h)]
def shift(v,t,d,n):
 return tuple((x+t*y)%n for x,y in zip(v,d))
def rows(n,k,l,r):
 v=(1,1,1,k,k,k)
 return [(0,x,y,*w)for x,y in shapes(n,l) for w in torus(n,r)],v
def simplify(w,v,n):
 g=-(w[0]*pow(v[0],-1,n))
 return shift(w,g,v,n)
def project_key(w,Q,v,n):
 return simplify(project(w,Q),project(v,Q),n)
def arrows(S,mv,n):
 D=[]
 for j in range(len(mv)):
  Z=defaultdict(list);p=mv[:j]+mv[j+1:]
  for w in S:
   r=simplify(w[:j]+w[j+1:],p,n);Z[r].append(w)
  D.append({w:tuple(x for x in A if x!=w) for A in Z.values()for w in A})
 return {w:[d[w]for d in D]for w in S}
def peel(N,S,k):
 while S:
  T={x for x in S if sum(any(y in S for y in L)for L in N[x])>=k}
  if len(T)==len(S):break
  S=T
 return S
def reduce_core(N,S):
 R=list(S);random.shuffle(R)
 for x in R:
  if x in S and (P:=peel(N,S-{x},4)):
   S=P
 return S
def projection(s,H,d,n,P):
 vals=defaultdict(list)
 for w,z in H.items():
  vals[project_key(w,P,d,n)].append(z)
 T={u:s.any(L)for u,L in vals.items()}
 return T,arrows(T,project(d,P),n)
def boxes(s,T,d,n,P):
 # d=(1,1,1,k,k,k). All local binary squares in each degree-3 graph
 # are translates when the cycle is long enough.
 v=project(d,P)
 A=sorted(set(w[:2]for w in T))
 zz=[]
 for i in [0,1]:
  Q=P[i*2:i*2+2]
  L={simplify(t[2*i:2*i+2],(1,1),n)[1]for t in T}
  X={(a,(a+b)%n)for a in range(n)for b in L}
  M=[]
  for a in range(n):
   for c in range(a+1,n):
    S={y for x,y in X if x==a and (c,y)in X}
    for E in combinations(S,2):M.append(list(product([a,c],E)))
  if not i:M=[r for r in M if r[0][0]==0 or r[-1][0]==0]
  zz.append(M)
 for A,B in product(*zz):
  z=set(T[simplify(a+b,v,n)]for a,b in product(A,B))
  s.add(*(-t for t in z))
def build(n,k,l,r,mode,always):
 s=Sat()
 R,d=rows(n,k,l,r);H={w:s.var(True) for w in R}
 s.add(*H.values())
 D=arrows(H,d,n)
 for x,z in H.items():
  L=D[x]
  for j in always:s.add(-z,*(H[t]for t in L[j]))
  for a,b in combinations([i for i in range(6)if i not in always],2):
   s.add(-z,*(H[y]for j in (a,b)for y in L[j]))
  s.phase(-z)
 # Each margin of three has a full 3-dimensional projection whenever
 # any one slot outside that margin lacks all moves. This is automatic.
 M={}
 for P in combinations(range(6),4):
  T,N=projection(s,H,d,n,P)
  M[P]=(T,N)
  s.add(*(-z for z in T.values()))
  if P[1]<3 and P[2]>=3 and 'b'in mode:boxes(s,T,d,n,P)
  if 'l'in mode and P[1]<3 and P[2]>=3:
   O=[]
   for w,z in T.items():
    for A in N[w]:
     v=s.var();s.add(-v,z)
     for y in A:s.add(-v,-T[y])
     O.append(v)
   s.add(*O)
 return s,H,M
def solve(n,k,l,r,mode,always,lim=20000,trial=250):
 start=time.monotonic();s,H,M=build(n,k,l,r,mode,always)
 print('start',n,k,l,r,always,s.n,s.m,s.elapsed(),flush=True)
 for j in range(trial):
  if s.solve(lim)!=10:
   print('end',n,k,j,s.status,round(time.monotonic()-start,2),flush=True);return False
  S={w for w,z in H.items()if z in s.v}
  bad=[]
  for P,(T,N)in M.items():
   V=peel(N,{w for w,z in T.items() if z in s.v},4)
   if not V:continue
   bad.append(len(V))
   tries=2 if len(V)<300 else 1
   for zz in range(tries):
    B=reduce_core(N,V) if len(V)<300 else V
    s.add(*(-T[x] for x in B))
  if j%20==0:print("model",j,len(S),len(bad),sum(bad),s.elapsed(),flush=True)
  if not bad:
   V=[shift(w,t,(1,1,1,k,k,k),n)for w in S for t in range(n)]
   print('FOUND',n,k,len(V),construct.active_counts(V),construct.dimension(V),flush=True)
   Path(f'cyclic-{n}-{k}-{l}-{r}-'+''.join(map(str,always))+'.json').write_text(json.dumps(sorted(V)))
   return True
 print("limit",s.elapsed(),flush=True)
if __name__=="__main__":
 l,r=map(int,sys.argv[1:3])
 for p in sys.argv[6:]:
  n=int(p)
  for k in range(1,1+n//2):
   if gcd(k,n)>1:continue
   if solve(n,k,l,r,sys.argv[3],list(map(int,sys.argv[4])),int(sys.argv[5])):break

