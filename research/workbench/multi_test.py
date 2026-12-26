from ori2 import *
def readmulti(line):
 E=[]
 for x in line.split()[2:]:
  a,r,b,p=x.split('.')
  E.append((int(a),int(r),int(b),tuple(map(int,p))))
 n=len(E[0][-1]);T=1+max(max(a,b) for a,r,b,p in E)
 C=[]
 for a,r,b,p in E:
  for a,r,b,p in [(a,r,b,p),(b,p[r],a,inv(p))]:
   q=[-1]*(T*n);q[a*n:(a+1)*n]=[b*n+j for j in p]
   C.append((a*n+r,tuple(q)))
 return C,n,T
class MNet(Net):
 def __init__(self,C):
  super().__init__(C)
  self.lim=len(C[0][1])
 def copy(self):
  r=MNet.__new__(MNet);r.C=self.C;r.n=self.n;r.V=self.V.copy();r.E=[x.copy() for x in self.E];return r
def cmpts(C,A):
 comp={};marks=defaultdict(list)
 count=0
 for U in A:
  for j in U:
   if (U,j) in comp:continue
   count+=1;todo=[(U,j)];comp[U,j]=count
   for W,k in todo:
    for r,p in C:
     if p[k]<0 or (r in W and k!=r):continue
     Y=tuple(sorted(p[x] for x in W));y=p[k]
     if k==r:marks[count].append((W,Y))
     if (Y,y) not in comp:
      comp[Y,y]=count;todo.append((Y,y))
 return comp,marks
def graph(C,n,T):
 A=set(U for j in range(T)for U in combinations(range(j*n,j*n+n),4))
 comp,marks=cmpts(C,A)
 return A,comp,marks
def strength(C,n,T,limit=120,fold=2):
 A,comp,marks=graph(C,n,T)
 R=A;hist=[]
 while R:
  new=set();safe={l for l,L in marks.items() if any(X in R and Y in R for X,Y in L)}
  for U in sorted(R):
   for j in U:
    if comp[U,j] not in safe:
     b=MNet(C)
     try:
      for z in range(fold):
       if not b.block(U,j,R,limit):break
     except Overflow:pass
     except Conflict:
      # Paths to this component may start with a marked edge when its
      # endpoint is not live. Do not equate different starting points.
      continue
     break
   else:new.add(U)
  hist.append(len(new))
  if len(new)==len(R):return R,hist
  R=new
 return R,hist
if __name__=="__main__":
 for p in sys.argv[1:]:
  stat=Counter()
  t=time.monotonic()
  for j,line in enumerate(open(p)):
   C,n,T=readmulti(line)
   R,v=strength(C,n,T)
   stat[len(R)]+=1
   if not R:print("open",p,j,v,line.strip(),flush=True)
  print(p,round(time.monotonic()-t,2),stat,flush=True)

