from vgame import *
def tryall(n,r,block=True,use_auto=False):
 g=Game(n,r)
 T,m,A,P,sig=next(gen(n,(r,2,3,4),True))
 assert sig(P)==g.sig(P)
 PA=sorted(P)
 # Free moves with parameter changing only one flag.
 E={((0,)+w[1:],i)for w,i in P if (0,)+w[1:] in T}
 if not block:E=set()
 A=A if use_auto else 0
 L=g.sig(set(P)|E)|A;Z={0}if block else set()
 print("n",n,r,"need",len(P),len(E),"L",L.bit_count(),"ordinary",g.core(L).bit_count())
 def test(Ms,L):
  K=g.all
  while K:
   U=g.shift(K)&L
   new=g.all
   for f in Ms:
    new&=g.core(f|U)
    if not new:break
   if new==K:return new
   K=new
  return 0
 for p in PA:
  Ms=[]
  for f in sorted({m.aut(x)for x in settings(T,p,Z)},key=int.bit_count):
   if all(f&b!=b for b in Ms)and not g.core(f):Ms.append(f)
  K=test(Ms,L)
  if not K:continue
  best=L
  for k in range(10):
   Q=[1<<i for i in range(len(T)*4)if L>>i&1];random.shuffle(Q)
   W=L
   for f in Q:
    if test(Ms,W^f):W^=f
   if W.bit_count()<best.bit_count():best=W
  print("core",K.bit_count(),p,best.bit_count(),[(w,i)for w in sorted(T)for i in range(4)if sig([(w,i)])&best],flush=True)
if __name__=="__main__":
 for n in [164,156]:
  for r in (0,1):
   for locked,auto in product((False,True),repeat=2):
    print("locked",locked,"auto",auto,flush=True)
    tryall(n,r,locked,auto)

