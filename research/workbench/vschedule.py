from vslots import *
from arbsparse import sparse
def prepacked(H,P,G=[],bothfree=True):
 m=Packed(H)
 R=[];A=0
 for g in G:A|=m.aut(g)
 for w,i in P:
  opt=[]
  zeros=[j for j in (0,1) if not w[j]]
  v=list(w)
  def add(sel):
   out=0
   for J,T,ids,adj,off in m.test:
    if i not in J or sel>=0 and sel in J:continue
    for u in T:
     if any(k!=i and x!=w[k]and(k>=2 or x) for k,x in zip(J,u)):continue
     if sel==-1 and u[J.index(i)]!=w[i]:continue
     out|=1<<(off+len(J)*ids[u]+J.index(i))
   return out
  L=add(-1)
  if not zeros:A|=L
  elif len(zeros)>1 and bothfree:continue
  else:
   out=add(zeros[0])
   opt=(L,out)
   R.append((w,i,opt))
 return m,A,R
def minimize(m,A,V):
 def small(t):
  for i,q in enumerate(V):
   if t>>i&1 and not m.valid(A|sum0(q[0]for j,q in enumerate(V) if j!=i and t>>j&1)):
    t^=1<<i
  return t
 return small((1<<len(V))-1)
def sum0(U):
 y=0
 for x in U:y|=x
 return y
def schedule(m,A,R,verbose=True):
 if not m.valid(A):return 'base'
 s=Sat()
 v=[s.var(True) for w,i,opt in R]
 if verbose:print('start',len(R),flush=True)
 for r in range(5000):
  if s.solve()!=10:s.close();return False
  V=[(o[int(v[k]in s.v)],v[k] if v[k] in s.v else -v[k])for k,(w,i,o)in enumerate(R)]
  if m.valid(A|sum0(q[0]for q in V)):
   res=[(w,i,int(v[k]in s.v)) for k,(w,i,o)in enumerate(R)]
   if verbose:print('solution',r,Counter(t for _,_,t in res),flush=True)
   s.close();return res
  for _ in range(2):
   random.shuffle(V)
   t=minimize(m,A,V)
   s.add(*(-q[1] for j,q in enumerate(V) if t>>j&1))
 s.close();return None
def check(path):
 H=private(path);P=sorted(ports(H,6))
 print(path,len(H),len(P),flush=True)
 m,A,R=prepacked(H,P)
 ans=schedule(m,A,R);print('weak',str(ans)[:150],flush=True)
 G=repairgroups(H)
 m,A,R=prepacked(H,list(remaining(H,G)),G)
 ans=schedule(m,A,R);print('fixed',str(ans)[:150],flush=True)
if __name__=="__main__":
 for path in sys.argv[1:]:check(path)

