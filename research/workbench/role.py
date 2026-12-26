from quicksolver import *
from itertools import permutations
def seed(A,B,n,mode="s"):
 a=len(A);b=len(B)
 I=[r for r in range(3)]
 groups=[[i for i in range(a)if A[i]==r]for r in I],[[j for j in range(b)if B[j]==r]for r in I]
 def permute(P,axes):
  i,j,*x=P
  return (groups[0][axes[A[i]]][groups[0][A[i]].index(i)],groups[1][axes[B[j]]][groups[1][B[j]].index(j)],*(x[axes.index(t)]for t in range(3)))
 autos=[(0,1,2)]
 if 'r'in mode:autos=[(0,1,2),(1,2,0),(2,0,1)]
 if 'p'in mode:autos=list(permutations(I))
 def forms(P):
  for g in autos:
   yield permute(P,g)
   if 's'in mode:yield permute((P[1],P[0],*P[2:]),g)
 s=Sat()
 H={}
 L=defaultdict(list)
 for i,j in product(range(a),range(b)):
  if A[i]==B[j]:continue
  for x in product(range(n),repeat=3):
   w=(i,j,*x)
   if w not in H:
    z=s.var(True);s.phase(-z)
    for v in set(forms(w)):
     H[v]=z
   L[i,j].append(H[w])
 D=maskaxes(H)
 s.add(*H.values())
 for P,c in L.items():
  if 'a'in mode:s.add(*c)
 for w,v in H.items():
  for j,N in enumerate(D[w]):
   if j==0 and w[2+B[w[1]]]==0:continue
   if j==1 and w[2+A[w[0]]]==0:continue
   s.add(-v,*N)
 # Every label occurs.
 if 'f'in mode:
  for i in range(2):
   for j in range((a,b)[i]):s.add(*(v for w,v in H.items()if w[i]==j))
 variants=[]
 def add(T,ignore,desc):
  D=maskaxes({w:w for w in T})
  M={w:tuple(L for h,L in enumerate(D[w])if not ignore(w,h))for w in T}
  variants.append((desc,T,M))
  def orb(w):
   if desc<2:
    i=w[0]
    return set((groups[desc][g[(A,B)[desc][i]]][groups[desc][(A,B)[desc][i]].index(i)],*(w[1+g.index(j)]for j in range(3)))for g in autos)
   return {w}
  if 'n'in mode:return
  O=[]
  for w,u in T.items():
   if 'c'in mode:
    # some tag move must be absent in an initial 4-projection
    for i in range(1 if desc<2 else 2):
     if ignore(w,i):continue
     L=D[w][i];z=s.var()
     s.add(-z,u)
     for y in L:s.add(-z,-T[y])
     O.append(z)
  if 'c'in mode:s.add(*O)
 for j in range(2):
  if j==1 and 's'in mode:break
  vals=defaultdict(set)
  for w,v in H.items():
   u=(w[j],*w[2:]);vals[u].add(v)
   if 'v' not in mode:
    t=1+(A,B)[j][w[j]];vals[u[:t]+(0,)+u[t+1:]].add(v)
  T={u:s.any(e)for u,e in vals.items()}
  add(T,lambda w,h:h==0 and w[1:].count(0)>=2 and 'm' not in mode,j)
 for t in range(3):
  S=tuple(j for j in range(5)if j!=t+2)
  T=table(s,H,S)
  add(T,lambda w,h:h==0 and B[w[1]]==t or h==1 and A[w[0]]==t,2+t)
  if len(autos)>1:break
 return s,H,variants
def peel(M,G):
 while G:
  V={x for x in G if all(any(y in G for y in L)for L in M[x])}
  if len(V)==len(G):break
  G=V
 return G
def minic(C,M):
 if len(C)>100:return C
 P=list(C);random.shuffle(P)
 for x in P:
  if x in C:
   G=peel(M,C-{x})
   if G:C=G
 return C
def solve(A,B,n,mode='ps',seconds=40,lim=15000):
 hk=A+'-'+B+'-'+str(n)+'-'+mode
 A,B=list(map(int,A)),list(map(int,B))
 s,H,V=seed(A,B,n,mode)
 print('start',hk,len(H),s.n,s.m,s.elapsed(),flush=True)
 start=time.monotonic()
 for step in range(2000):
  if s.solve(lim)!=10:
   print('end',hk,step,s.status,s.elapsed(),flush=True);return
  bad=[]
  for d,T,M in V:
   G={x for x,v in T.items()if v in s.v}
   C=peel(M,G)
   if C:
    for _ in range(2 if len(C)<52 else 1):
     f=minic(C,M)
     s.add(*set(-T[x]for x in f))
    bad.append((d,len(C)))
  if step%50==0:print('step',hk,step,bad,s.elapsed(),flush=True)
  if not bad:
   R=[w for w,v in H.items()if v in s.v]
   print('found',hk,len(R),s.elapsed(),construct.dimension(R),flush=True)
   Path('role-'+hk+'.json').write_text(json.dumps((A,B,sorted(R))))
   return R
  if time.monotonic()-start>seconds:break
 print('limit',hk,s.elapsed(),flush=True)
if __name__=="__main__":
 for dim in sys.argv[2:]:
  n=int(dim[-1])
  A,B=(dim[:-1].split('-')if '-' in dim else [dim[:-1]]*2)
  solve(A,B,n,sys.argv[1])
