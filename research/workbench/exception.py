from cubeLP import *
from gen_sign import exact
from itertools import product,combinations
from math import prod
from collections import defaultdict
def extra(t,b,p,c,mode='',labels=0,partner=0,plabel=0,lp=None,side=0):
 # One exceptional coordinate with arbitrary activity
 # labels max marginal size, partner=max fiber other side, plabel bound pure
 assert t+b+p+c==7 and p<=2 and c<=2 and b<=4
 if lp is None:lp=LP()
 def x(*a):return lp.x(side,*a)
 def le(a,b,*s):lp.le(a,b,side,*s)
 def eq(a,b,*s):lp.eq(a,b,side,*s)
 K=range(t+1);J=range(min(3,b)+1);ranks=range(4);L=range(p+1);X=range(2)
 sig=signatures(b)
 g={};h={}
 for ix in product(J,ranks,ranks,L,X):
  j,A,d,f,e=ix
  if A+d>t or sum(ix)>3:continue
  v=g[ix]=x('g',*ix)
  caps=(b-j+1,t-A-d+1,t-A-d+1,(plabel-1)*(p-f+1) if plabel else None,labels-1 if labels else None)
  for idx,n in enumerate(ix):
   if n and caps[idx] is not None:
    low=list(ix);low[idx]-=1
    le(n*v,caps[idx]*g[tuple(low)],'g down',idx,*ix)
 def gs(fn):return sum((fn(*ix)*v for ix,v in g.items()),E())
 eq(g[0,0,0,0,0],1,'constant')
 if 'g'in mode:
  # Assume connected component and all labels present (or drop affected case)
  for i,q in enumerate([b,t,t,2*p,labels-1]):
   if q>0:
    le(q,g[tuple(int(m==i) for m in range(5))],'connected',i)
 for ix in product(K,J,ranks,L,X):
  k,j,d,f,e=ix
  if d>k or j+d+f+e>3:continue
  v=h[ix]=x('h',*ix)
  caps=[None,b-j+1,k-d+1,(plabel-1)*(p-f+1) if plabel else None,labels-1 if labels else None]
  for idx,n in enumerate(ix):
   if n and caps[idx] is not None:
    low=list(ix);low[idx]-=1
    le(n*v,caps[idx]*h[tuple(low)],'h down',idx,*ix)
 def hs(k,fn):return sum((fn(*ix[1:])*v for ix,v in h.items() if ix[0]==k),E())
 def H(k,j,d,f,e):return h.get((k,j,d,f,e),E())
 def stats(k,fn):return sum((fn(a,z,m)*x('V',k,mask) for (a,z,m),mask in sig.items()),E())
 for j in J:
  eq(sum(v for (k,i,*z),v in h.items() if i==j),gs(lambda i,*r:int(j==i)),'sizes',j)
  for d0 in range(1,4-j):
   for cut in ([t] if 'w' not in mode else range(t+1)):
    le(sum(v for (k,i,d,f,e),v in h.items() if i==j and d+f+e>=d0 and k<=cut),gs(lambda i,A,d,f,e:int(i==j and d+f+e>=d0 and A+d<=cut)),'quotient',j,d0,cut)
  if 'w'in mode:
   for cut in range(min(t,3-j)):
    le(sum(v for (k,i,d,f,e),v in h.items() if i==j and k<=cut),gs(lambda i,A,d,f,e:int(i==j and A+d<=cut)),'support',j,cut)
 def N(k):return x('N',k)
 def I(k):return x('I',k) if k else E()
 def U(k):return x('U',k) if 0<=k<t else E()
 def L3(k):return x('L',k) if k else E()
 def W(k):return x('W',k)
 def C(k):return x('C',k)
 def na(k,i):return stats(k,lambda a,z,m:a[i])
 def maxstar(w):
  # s=1 if exceptional active
  if c==0 or c==1 and (w or partner==2):return 0
  if c==1 or w or partner==2:return 1
  return 3
 def opts(k,i):
  return [(a,w) for w in X for a in range(min(t-k,maxstar(w))+1) if k+i+p+a+w==5]
 def crit(k,i,a,w):return x('C',k,i,a,w) if (a,w) in opts(k,i) else E()
 def ca(k,i):return sum((crit(k,i,a,w) for a,w in opts(k,i)),E())
 def wu(k,wanted):return sum((crit(k,i,a,w) for i in range(b+1) for a,w in opts(k,i) if w==wanted),E())
 def au(k):return sum((a*crit(k,i,a,w) for i in range(b+1) for a,w in opts(k,i)),E())
 def vs(k):return x('VS',k)
 le(sum(I(k)+U(k) for k in K),gs(lambda j,A,d,f,e:A+d),'g moves')
 le(sum(I(k) for k in K),gs(lambda j,A,d,f,e:d),'g sign')
 le(sum(p*N(k) for k in K),2*gs(lambda j,A,d,f,e:f),'g pure')
 le(sum(W(k) for k in K),2*gs(lambda j,A,d,f,e:e),'g extra')
 for k in K:
  eq(N(k),stats(k,lambda a,z,m:sum(a)),'row',k)
  for j in J:
   eq(hs(k,lambda i,*r:int(i==j)),stats(k,lambda a,z,m:z[j]),'bit slices',k,j)
   le(H(k,j,0,0,0),comb(t,k)*comb(b,j),'size cap',k,j)
  le(I(k),hs(k,lambda j,d,f,e:d),'h sign',k)
  le(p*N(k),2*hs(k,lambda j,d,f,e:f),'h pure',k)
  le(W(k),2*hs(k,lambda j,d,f,e:e),'h extra',k)
  eq(k*N(k)+L3(k),U(k-1)+2*I(k),'lines',k)
  le(L3(k),I(k),'full',k)
  le(W(k),N(k)-wu(k,0),'w max',k)
  le(wu(k,1),W(k),'w min',k)
  le(U(k),(t-k)*(N(k)-C(k))+au(k),'U max',k)
  le(au(k),U(k),'U min',k)
  eq(C(k),sum(ca(k,i) for i in range(b+1)),'critical',k)
  for i in range(b+1):
   if t+p+i+1<5:le(na(k,i),0,'too low',k,i)
   elif t+p+i+1==5:eq(na(k,i),ca(k,i),'eqcrit',k,i)
   else:le(ca(k,i),na(k,i),'cc',k,i)
  le(sum(max(0,6-k-p-i)*(na(k,i)-ca(k,i)) for i in range(b+1)),U(k)+W(k)-au(k)-wu(k,1),'needed',k)
  le(sum(max(0,5-k-p-i)*(na(k,i)-ca(k,i)) for i in range(b+1)),U(k)-au(k),'need stars',k)
  le(sum(max(0,6-t-p-i)*(na(k,i)-ca(k,i)) for i in range(b+1)),W(k)-wu(k,1),'need W',k)
 return lp,locals()
def keys():
 for c,p in ((0,0),(1,0),(1,1),(2,0),(2,1),(2,2)):
  for b in range(5-c):
   t=7-b-c-p
   if t<0:continue
   yield t,b,p,c

def run(mode,args):
 for t,b,p,c in keys():
  print(t,b,p,c,end='  ',flush=True)
  for f,r in sorted({(p,c),(c,p)}):
   for cfg in args:
    lp,q=extra(t,b,f,r,mode,*cfg)
    print(lp.solve().status,end=' ',flush=True)
   print('/',end='')
  print(flush=True)
if __name__=='__main__':run(sys.argv[1],[(),(4,2,5),(3,3,5),(2,3,5)])
