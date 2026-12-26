from vsat2 import *
def gen(n,J,G=False):
 H=pi.seed(n);F={w:pi.flags(n,pi.COLS,w) if G else set() for w in H};P=[(w,i)for w,i in sorted(pi.defects(H,F))if w[J[0]]]
 T=pi.project(H,J)
 must=[(project(w,J),J.index(i))for w,i in P]
 m=Packed(T)
 mreq=Counter(must)
 v={w:pi.flags(n,J,w) if G else set()for w in T}
 def sig(M):
  code=0
  for cols,W,ids,A,num in m.test:
   for w,i in M:code|=1<<(num+4*ids[w]+i)
  return code
 A=sig([(w,i)for w in v for i in v[w]])
 yield T,m,A,sorted(mreq),sig
def walk(n,r,ready=True):
 J=(r,2,3,4);T,m,A,P,sig=next(gen(n,J,ready))
 print(r,ready,len(T),len(P),flush=True)
 EXTRA=A|sig(P)|sig([((0,)+w[1:],i)for w,i in P if (0,)+w[1:] in T])
 print('init',m.valid(EXTRA))
 def getcompatible(p):
  for g in settings(T,p,{0}):
   f=m.aut(g)
   if m.valid(A|f):yield f,g
 bad=[]
 Q=[]
 for p in P:
  options=list(getcompatible(p));left=[(f,g)for f,g in options if m.valid(EXTRA|f)]
  Q.append(left)
  print(''.join(map(str,p[0])),p[1],len(options),len(left),end=' / ',flush=True)
  if not left:bad.append(p)
 print('\nbad',bad,flush=True)
 return T,P,m,A,EXTRA,Q
if __name__=="__main__":
 for r in (1,0):
  for ready in (True,False):walk(164,r,ready)
