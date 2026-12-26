from blockdiag import *
from landing import base
import time,random
def initial(n=164,q=2):
 H,D=base(n,q)
 return {w+(0,0)for w in H},{(w+(0,0),i)for w,i in D}
def naive(H,D,m=0,mode=0):
 E=[]
 alph=[set(c)for c in zip(*H)]
 for w,i in sorted(D,key=repr):
  j=([r for r in range(2) if w[r]==0][0] if w[0]or w[1]or mode==0 else (i-2 if mode==1 else 3-i if mode==2 else 1))
  for k in (5,6):
   p=exchange(7,j,k)
   M=[]
   for l,x in enumerate(w):
    if l==i:M.append({})
    elif l==j or l==k:M.append({0:0})
    elif (m>>l)&1:M.append({s:s for s in alph[l]})
    else:M.append({x:x})
   E.append((0,0,p,M))
 return E
def test(n=164,q=2):
 H,D=initial(n,q)
 start=time.time()
 T=Families([H])
 print("start",len(H),len(D),len(T.nodes),time.time()-start,flush=True)
 for m in (0,3):
  S=naive(H,D,m)
  T.prepare(S)
  C=T.core(True)
  print(m,len(C),histogram(C),time.time()-start,flush=True)
if __name__=="__main__":test()

