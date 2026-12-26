from generic import *
def edges(v,p):
 q,r=divmod(v,p)
 return comb(v,2)-r*comb(q+1,2)-(p-r)*comb(q,2)
@lru_cache(None)
def triangles(t,b):
 p=t+b
 val=[0]
 for e in range(1,edges(2*t+b,p)+1):
  n=next(n for n in range(2,2*t+b+1) if edges(n,p)>=e)
  val.append(max(val[e-d]+edges(d,p-1) for d in range(1,2*e//n+1)))
 return val
def tri(lp,q,verbose=False):
 t,b,g=q['t'],q['b'],q['g']
 val=triangles(t,b)
 B=sum(g(j,2-j) for j in range(3)); T=sum(g(j,3-j) for j in range(4))
 r=lp.solve(-B)
 if r.status==2:return -1
 mx=round(-r.fun+1e-8,5)
 if verbose:print('raw max',mx,'T',T(r.x),'upper',val[int(mx)])
 while 1:
  u=int(mx+1e-6)
  if u==0:return 0
  # all possible edges <=u
  ratio=max(val[i]/i for i in range(1,u+1))
  lp.le(10**6*T,int(10**6*ratio+1)*B,'triangles',u)
  lp.le(B,u,'edges',u)
  r=lp.solve(-B)
  if r.status==2:return -2
  mx=-r.fun
  if verbose:print('next max',mx,'T',T(r.x),'upper',val[int(mx+1e-6)])
  if int(mx+1e-6)==u:return u
if __name__=='__main__':
 for n in range(6,9):
  for t in range(4,n+1):
   print(t,n-t,end=' ')
   for free in [0,1,2,t]:
    lp,q=generic(t,n-t,free)
    print(tri(lp,q),end=' ',flush=True)
   print()

