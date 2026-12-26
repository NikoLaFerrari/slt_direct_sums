from gluecheck import *
def moves(w,mode=0):
 x,y,a,b,z=w
 return (0,1)+tuple(i for i,yes in enumerate({
    0:[x*y,x*y,x*y],
    1:[x,y,1],
    2:[x*y*z,x*y*z,1],
    3:[x*y,x*y,1],
    4:[x,y,x*y],
    5:[x*z,y*z,1],
    6:[1,1,1],
 }[mode],2) if yes)
def ports(H,mode=0,Pnum=2):
 A=maskaxes({w:w for w in H})
 for w,N in A.items():
  for i in moves(w,mode):
   if not N[i]:yield w,i
def portdata(H,p,mode=0,Pnum=2):
 for w,i in p:
  yield [{w[j] for m in [0] if j!=i}|({0}if j<Pnum else set()) for j in range(len(w))]
def peelplus(H,p,mode=0,Pnum=2):
 A=maskaxes({w:w for w in H})
 D=list(portdata(H,p,mode,Pnum))
 R=set(H)
 while R:
  G=set()
  for w in R:
   if not all(any(u in R for u in A[w][i]) or any(w[i] not in f[i] and all(w[j] in f[j] for j in range(len(w))if i!=j)for f in D)for i in moves(w,mode)):continue
   G.add(w)
  if G==R:break
  R=G
 return R
def projtest(H,P,zero={0,1}):
 F=defaultdict(set)
 groups=[{i:({w[i]} if i!=j else set())|({0}if i in zero else set()) for i in range(len(w))} for w,j in P]
 for U in combinations(range(len(next(iter(H)))),4):
  T={project(w,U)for w in H}
  A=maskaxes({w:w for w in T})
  M={}
  for w,B in A.items():
   M[w]=[N for i,N in enumerate(B)if not any(w[i]not in g[U[i]] and all(w[j] in g[U[j]]for j in range(4)if j!=i)for g in groups)]
  R=T
  while R:
   G={w for w in R if all(any(v in R for v in ns)for ns in M[w])}
   if G==R:break
   R=G
  F[U]=len(T),len(R)
 return F
def tryall(H,mode=0):
 P=list(ports(H,mode))
 print(len(H),len(P),P[:4],list(projtest(H,P).values()),list(projtest(H,P,set()).values()))
 for w,i in P[:7]:print(w,i,list(projtest(H,[(w,i)]).values()),list(projtest(H,[(w,i)],set()).values()))
if __name__=="__main__":
 for p in sys.argv[1:]:
  H=decode(Path(p).read_text().splitlines()[-1])
  tryall(H,1 if '-1'in p else 0)
