from multi_cond import *
from functools import lru_cache

class Small(MNet):
 def start(self):
  for j,(a,p) in enumerate(self.C):
   k=self.new(p[a])
   self.E[k][j^1]=a
   self.E[a][j]=k
  return self
 def key(self,radius=1):
  Q=list(range(self.n));D={v:v for v in Q}
  for _ in range(radius):
   for j in range(len(Q)):
    for u in self.E[Q[j]]:
     if u>=0 and u not in D:D[u]=len(Q);Q.append(u)
  return (tuple(self.V[x]for x in Q),tuple(tuple(D.get(v,-1) for v in self.E[x]) for x in Q))
 def reset(self,s):
  self.V=list(s[0]);self.E=[list(x)for x in s[1]];return self

def study(C,n,T,maxdepth=2,cap=1600,verbose=False):
 A,comp,marks=graph(C,n,T)
 eq=equiv(C,A);K=len(eq)
 touch=defaultdict(set);ex={}
 for y in A:
  for i in y:
   t=comp[y,i];touch[t].add(y);ex[t]=(y,i)
 by={y:set(comp[y,i]for i in y)for y in eq}
 stats=Counter()
 obj=Small(C).start();ini=obj.key()
 @lru_cache(maxsize=20000)
 def step(data,k,Q):
  obj.reset(data)
  stats["step"]+=1
  U,j=ex[k]
  # Must start at a surviving four-set.
  if U not in Q:
   U=min(Q&touch[k]);j=next(i for i in U if comp[U,i]==k)
  for t in range(5):
   try:obj.block(U,j,Q,800)
   except Overflow:
    stats['overflow']+=1
    return data
   except Conflict:
    stats['conflict']+=1
    return None
   nxt=obj.key()
   if nxt==data:return data
   data=nxt;obj.reset(data)
  return data
 @lru_cache(maxsize=None)
 def prove(data,depth):
  if stats['calls']>cap:return False
  stats['calls']+=1
  stats['depth-'+str(depth)]+=1
  R=A
  while R:
   new=set();bad={k for k,L in marks.items() if any(X in R and Y in R for X,Y in L)}
   good=set()
   for U in eq:
    if U not in R:continue
    for k in sorted(by[U]):
     if k in bad:continue
     if k in good:break
     # Keep ALL of R as a goal for newly enabled triple paths.
     r=step(data,k,frozenset(R))
     if r==None or (depth>0 and r!=data and prove(r,depth-1)):
      bad.add(k);continue
     good.add(k);break
    else:new.update(eq[U])
   if verbose and data==ini:print(depth,len(R),len(new),stats,flush=True)
   if len(new)==len(R):return True
   R=new
  return False
 ans=False
 for k in range(maxdepth+1):
  if prove(ini,k):
   ans=True;break
 return ans,k,stats
if __name__=="__main__":
 for index,(p,j,line)in enumerate(saved(sys.argv[1])):
  C,n,T=readmulti(line);start=time.monotonic()
  v,r,st=study(C,n,T,int(sys.argv[2]),int(sys.argv[3]))
  print(index,p,j,int(v),r,dict(st),round(time.monotonic()-start,2),flush=True)

