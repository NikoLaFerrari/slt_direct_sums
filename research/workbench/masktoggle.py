from glueports import *
def simple(H,p,G):
 for J in combinations(range(len(p[0])),4):
  T={project(v,J) for v in H};M=maskaxes({v:v for v in T})
  F={v:{i for i in range(4) if v[i] not in G[J[i]] and all(j==i or v[j] in G[J[j]] for j in range(4))} for v in T}
  R=T
  while R:
   D={v for v in R if all(i in F[v] or any(t in R for t in N)for i,N in enumerate(M[v]))}
   if D==R:break
   R=D
  if R:return False
 return True
def expand(H,G):
 C=[{a:sum(1<<j for j,D in enumerate(G) if a not in D[k])for a in c}for k,c in enumerate(zip(*H))]
 return {tuple((x,t&C[i][x])for i,x in enumerate(w)) for w in H for t in range(1<<len(G))}
class Packed:
 def __init__(self,H,k=4):
  self.H=H;self.test=[]
  number=0
  for J in combinations(range(len(next(iter(H)))),k):
   T={project(v,J) for v in H};M=maskaxes({v:v for v in T})
   ids={v:j for j,v in enumerate(T)}
   A=[[(sum(1<<ids[t] for t in N),1<<(number+ids[v]*k+i)) for i,N in enumerate(M[v])]for v in T]
   self.test.append((J,T,ids,A,number))
   number+=len(T)*k
 def aut(self,G):
  M=0
  for J,T,ids,A,r in self.test:
   V=[G[j] for j in J]
   k=len(J)
   for w in T:
    D=[i for i,x in enumerate(w) if x not in V[i]]
    if len(D)==1:M|=1<<(r+k*ids[w]+D[0])
  return M
 def valid(self,M):
  for J,T,ids,A,r in self.test:
   R=(1<<len(T))-1
   while R:
    Q=R
    while Q:
     b=Q&-Q;c=A[b.bit_length()-1];Q^=b
     for a,v in c:
      if not a&R and not v&M:
       R^=b;break
    if R==(1<<len(T))-1:return False
    old=R
    Q=R
    while Q:
     b=Q&-Q;c=A[b.bit_length()-1];Q^=b
     for a,v in c:
      if not a&R and not v&M:
       R^=b;break
    if R==old and R:return False
  return True
def powers(S):return [set(T)for j in range(len(S)+1)for T in combinations(S,j)]
def settings(H,p,zero={0,1}):
 w,i=p;C=list(map(set,zip(*H)))
 A=[]
 for j,c in enumerate(C):
  lo={0} if j in zero else set()
  if j==i:
   if w[j] in lo:return
   hi=c-{w[j]}
  else:lo.add(w[j]);hi=c
  A.append([lo|s for s in powers(hi-lo)])
 yield from product(*A)
def solve(H,P,zero={0,1},verb=True):
 m=Packed(H)
 palettes=[]
 for p in P:
  opt={}
  tot=0
  for g in settings(H,p,zero):
   tot+=1
   a=m.aut(g)
   if any(a&b==b for b in opt):continue
   if m.valid(a):
    opt={b:v for b,v in opt.items() if b&a!=a}
    opt[a]=g
  if verb:print(p,tot,len(opt),flush=True)
  if not opt and not verb:return
  palettes.append(opt)
 def rec(t,M,L):
  if t==len(palettes):return L
  for b,g in palettes[t].items():
   if m.valid(M|b):
    r=rec(t+1,M|b,L+[g])
    if r:return r
 sol=rec(0,0,[])
 if sol:
  if verb:print('FOUND',sol,flush=True)
  if len(P)<=8:
   H1=expand(H,sol)
   if verb:print(len(H1),construct.active_counts(list(H1)),construct.dimension(H1),flush=True)
   assert construct.dimension(H1)<=3
  return sol
if __name__=="__main__":
 for p in sys.argv[1:]:
  H=decode(Path(p).read_text().splitlines()[-1])
  solve(H,list(ports(H)))
