from abelian import *
from swdiagram import one
def get(expand=True):
 R,E,D=one()
 L=[]
 for e in E:
  a,i,b,p=e
  h=D[e]
  for k in range(1+expand):
   U=a+8*k; V=b+8*(k^h)if expand else b
   if (V,p[i],U,p)not in L:L.append((U,i,V,p))
 return R,L
def true(E,R):
 # slot order A, current_X, Z, opposite_X.
 def row(u):
  a,x,z=R[u%8]
  def flip(x):return 1-x if u>=8 and x<2 else x
  return (1<<flip(a),1<<x,1<<flip(z),1)
 B={};D={}
 for j,(u,i,v,p)in enumerate(E):
  t=1<<j
  x=((row(u)[i]^row(v)[p[i]]) | (8 if p!=(0,1,2,3) else 0))<<(4*i)
  assert x
  while x:
   b=x.bit_length()-1
   if b not in D:D[b]=x,t;break
   a,c=D[b];x^=a;t^=c
  if not x:insert(B,t)
 return B
if __name__=="__main__":
 R,E=get()
 s=Solve(E,3);T=true(E,R)
 print("true",key(T),s.peel(T),len(s.row_space(T)),flush=True)
 for cap in [1,100,1000,10000]:
  random.seed(16)
  t=time.monotonic();a=s.solve(cap,True)
  print(bool(a),s.stat,s.best,len(s.cache),round(time.monotonic()-t,3),flush=True)
  if a:
   B,_=a;print(key(B),s.peel(B),len(s.row_space(B)),flush=True)
   break
