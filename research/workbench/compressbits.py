from gluefull import *
from math import prod
from collections import defaultdict
def subs(v):
 L={0}
 for a in v:L|={z^a for z in L}
 return L
def bitmaps(H,P,V,B):
 D={}
 for r,C in enumerate(zip(*H)):
  for x in set(C):
   G=[V[j] for j,g in enumerate(B)if x in g[r]]
   D[r,x]=subs(G)
 if any(z in D[i,w[i]]for (w,i),z in zip(P,V)):return
 return D
def tog(m,D,V):
 U=sorted(subs(V));s=len(m.H)
 n=len(next(iter(m.H)))
 A=[tuple({x for (j,x),T in D.items()if z in T and j==i}for i in range(n))for z in U[1:]]
 mask=0
 for a in A:
  mask|=m.aut(a)
  if not m.valid(mask):return
 return True
def generate(H,D,V):
 K=subs(V)
 C={(r,x,t):min(t^y for y in Y)for (r,x),Y in D.items()for t in K}
 return compress({tuple((x,C[i,x,t]) for i,x in enumerate(w))for w in H for t in K})
def tuples(n,k):
 def go(P,d):
  if len(P)==n:
   if d==k:yield P
   return
  if d+n-len(P)<k:return
  for x in range(1,(1<<d)+int(d<k)):yield from go(P+[x],d+int(x==1<<d))
 yield from go([],0)
def tst(H,P,l=1,r=3):
 m=Packed(H);B=list(portdata(H,P))
 for k in range(l,r+1):
  cnt=0
  for V in tuples(len(P),k):
   D=bitmaps(H,P,V,B)
   if not D:continue
   cnt+=1
   if tog(m,D,V):
    print("found",k,V,flush=True)
    T=generate(H,D,V);verify(T);return V,D
  print(k,cnt,flush=True)
if __name__=="__main__":
 H=initial();P=sorted(ports(H));tst(H,P)
