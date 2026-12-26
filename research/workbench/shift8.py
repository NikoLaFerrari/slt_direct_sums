from compact8 import *
from collections import deque
def test(g,k,C,m):
 def orient(r):
  e,f,s=r
  for x in g[e]:yield 0,f,vshift(x,-s,m)
  for y in k[f]:yield 1,e,vshift(y,s,m)
 # actual W after discarding all connector x connector or grid x connector opposite (pendant rule).
 t=set((e,f,(b-a)%m)for (e,a),(f,b),z in C)
 j=set()
 for v in t:
  if v[2]==0:j.add(v)
def score(p,T,labels,m):
 # minimal remaining relation after step 1, ignoring order of T, connectors collapsed
 F=defaultdict(set)
 mG=Graph(p.G);mK=Graph(p.K)
 out=set()
 active=defaultdict(set)
 for side in [0,1]:
  V=set().union(*(p.Q if side==0 else p.U))
  for k,l in enumerate(labels):
   for j in T[k][1-side]:
    if side==0:active[j,l].update(V)
 # first special case no triangles
 if set(labels)&{(i-j)%m for i in labels for j in labels}:return
 for i,j in permutations(range(len(T)),2):
  F[(labels[j]-labels[i])%m].update(product(T[i][0],T[j][1]))
 P=Pair(mG,mK)
 return Counter({l:len(P.peel(R))for l,R in F.items() if R})
def savecase(p,T,l,m,label):
 H=compact(p,T,l,m);C,h,n=folding(*H,m,True)
 print('case',label,len(p.C),len(T),m,len(H[-1]),16*m*len(H[-1]),sum(n.values()),min(n),len(C),len(h),flush=True)
 if C or min(n)<2: return False
 Path(label+'.json').write_text(json.dumps((p.G,p.K,sorted(p.C),list(map(sorted,p.Q)),list(map(sorted,p.U)),T,l,m)))
 return True
def loadcase(label):
 G,K,C,Q,U,T,l,m=json.load(open(label+'.json'))
 p=Piece(list(map(tuple,G)),list(map(tuple,K)),set(map(tuple,C)),list(map(set,Q)),list(map(set,U)))
 return p,T,l,m
def find(p,T,label,ntrials=10):
 for m in range(2*len(T)+1,7*len(T)+6,7):
  for j in range(ntrials):
   l=random.sample(range(1,m),len(T))
   H=compact(p,T,l,m)
   C,h,n=folding(*H,m)
   if not C and savecase(p,T,l,m,label):return
if __name__=="__main__":
 random.seed(123)
 for z in sys.argv[1:]:
  p=readbase(z)
  assert not p.status()
  T=get_cover(p,d=0,time=1)
  find(p,T,'success8-'+z)

