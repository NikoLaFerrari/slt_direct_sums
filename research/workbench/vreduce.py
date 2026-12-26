from vgame import *
def verify(n,r,probe,cap=0):
 g=Game(n,r)
 p=next(p for p in g.P if ''.join(map(str,p[0]))+str(p[1])==probe)
 F=[g.sig([q])|g.sig([((0,)+q[0][1:],q[1])]) if (0,)+q[0][1:] in g.T else g.sig([q])for q in g.P]
 L=0
 for f in F:L|=f
 print("p",p,"req",len(g.P),L.bit_count(),g.code2.bit_count())
 allm=[]
 for M in settings(g.T,p,{0}):
  f=0;ok=[]
  for w,k in g.ids.items():
   v=[i for i in range(4)if w[i]not in M[i]]
   if len(v)==1:f|=1<<(4*k+v[0])
  allm.append((f,M))
 print('patterns',len(allm),len([q for q,m in allm if not g.core(q)]))
 def test(L,debug=0):
  K=g.all
  while K:
   M=g.shift(K)&L
   common=g.all;U=[]
   for f,m in allm:
    if g.core(f):continue
    V=g.core(M|f);U.append(V)
    common&=V
    if not common:break
   if debug:print('step',K.bit_count(),common.bit_count(),Counter(v.bit_count()for v in U))
   if common==K:return common
   K=common
  return 0
 C=test(L,1)
 if not C:return
 def fasttest(L):
  K=g.all
  while K:
   M=g.shift(K)&L
   common=g.all
   for f in mmin:
    V=g.core(M|f);common&=V
    if not common:return 0
   if common==K:return K
   K=common
  return 0
 mmin=[]
 for f,m in sorted(allm,key=lambda s:s[0].bit_count()):
  if g.core(f):continue
  if all(a&f!=a for a in mmin):mmin.append(f)
 print('min',len(mmin))
 def details(M):
  return [(w,j)for w,k in sorted(g.ids.items())for j in range(4)if M>>(k*4+j)&1]
 def shrink(L):
  M=L
  v=details(L);random.shuffle(v)
  for p0 in v:
   W=M^g.sig([p0])
   if fasttest(W):M=W
  return M
 rnds=[shrink(L)for j in range(1+cap)]
 M=min(rnds,key=int.bit_count);V=test(M,1)
 print('smaller',details(M),flush=True)
 print('drop',[w for w,j in g.ids.items()if not V>>j&1])
 req=set(g.P)
 good=[f for f in mmin if g.core(M|f)==V]
 print(len(good),'exact min cores')
if __name__=="__main__":
 for r,p in [(1,'11121'),(0,'22122')]:verify(164,r,p,3)
