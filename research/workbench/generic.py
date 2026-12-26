from cubeLP import *
def generic(t,b,free=8,mode=0):

 lp=LP();x,le,eq=lp.x,lp.le,lp.eq
 sig=signatures(b)
 KS=range(t+1);JS=range(min(3,b)+1);DS=range(4)
 def g(j,d):return x('g',j,d) if 0<=d<=3-j and d<=t and j in JS else E()
 def h(k,d,j=0):return x('h',k,d,j) if 0<=d<=3-j and d<=k and j in JS else E()
 def M(r,l):return x('M',r,l) if 0<=l<=3-r<=b else E()
 def C(k):return x('C',k) if 5-b-free<=k<=5 else E()
 def U(k):return x('U',k) if 0<=k<t else E()
 def L(k):return x('L',k) if k>0 else E()
 def I(k):return x('I',k) if k>0 else E()
 def A(k):return x('A',k)
 def N(k):return x('N',k)
 def sf(k,f):return sum((f(a,z,at)*x('V',k,m) for (a,z,at),m in sig.items()),E())
 eq(g(0,0),1,'connected constant')
 eq(g(0,1),2*t,'connected degree')
 if b: eq(g(1,0),b,'bit edges')
 for j in JS:
  for d in DS:
   if d==0:le(g(j,d),comb(b,j),'g cap',j)
   if d:le(d*g(j,d),2*(t+1-d)*g(j,d-1),'g d',j,d)
   if j:le(j*g(j,d),(b+1-j)*g(j-1,d),'g j',j,d)
  eq(sum(h(k,d,j) for k in KS for d in DS),sum(g(j,d) for d in DS),'size',j)
  for p in range(1,4-j):
   hh=sum(h(k,d,j) for d in range(p,4-j) for k in KS)
   le(hh,sum(g(j,d) for d in range(p,4-j)),'quot g',j,p)
   le(hh,comb(b,j)*sum(comb(t,d)*sum(comb(d,i) for i in range(p,d+1)) for d in range(p,4-j)),'quot',j,p)
 for k in KS:

  for j in JS:
   eq(sum(h(k,d,j) for d in DS),sf(k,lambda a,z,at:z[j]),'slices',k,j)
   le(h(k,0,j),comb(t,k)*comb(b,j),'h cap',k,j)
   for d in DS:
    if d:le(d*h(k,d,j),(k+1-d)*h(k,d-1,j),'h d',k,j,d)
    if j:le(j*h(k,d,j),(b+1-j)*h(k,d,j-1),'h j',k,j,d)
  eq(N(k),sf(k,lambda a,z,at:sum(a)),'N',k)
  eq(A(k),sf(k,lambda a,z,at:sum(i*v for i,v in enumerate(a))),'A',k)
  le(A(k),2*sum(j*h(k,d,j) for j in JS for d in DS),'bit alg',k)
  le(I(k),sum(d*h(k,d,j) for j in JS for d in DS),'sign alg',k)
  eq(U(k-1),k*N(k)-2*I(k)+L(k),'up',k)
  le(L(k),I(k),'lines',k)
  le(U(k),(t-k)*(N(k)-C(k))+min(free,5-k,t-k)*C(k),'nocrit',k)
  le(sf(k,lambda a,z,at:sum(max(0,6-i-k)*v for i,v in enumerate(a))),U(k)+C(k),'moves',k)
  le(sf(k,lambda a,z,at:sum(max(0,6-i-t)*v for i,v in enumerate(a))),C(k),'forced crit',k)
  if 5-b-free<=k<=5:
   le(C(k),sf(k,lambda a,z,at:sum(v for i,v in enumerate(a) if k+i<=5<=k+i+min(t-k,free))),'crit',k)
  for threshold in range(min(t-k,free)+1):
   le(U(k), (t-k)*(N(k)-C(k))+threshold*C(k)+sf(k,lambda a,z,at:sum(max(0,min(t-k,free,5-k-i)-threshold)*v for i,v in enumerate(a))),'capup',k,threshold)
   le(threshold*C(k), U(k)+sf(k,lambda a,z,at:sum(max(0,threshold-(5-k-i))*v for i,v in enumerate(a) if k+i<=5<=k+i+min(t-k,free))),'lowup',k,threshold)
 le(sum(k*N(k)+U(k)+L(k) for k in KS),2*sum(d*g(j,d) for j in JS for d in DS),'alg')
 return lp,locals()
if __name__=='__main__':
 for n in range(6,9):
  for t in range(4,n+1):
   print(t,n-t,end=' ')
   for free in range(t+1):
    lp,q=generic(t,n-t,free)
    f=sum(q['N'](k) for k in q['KS'])
    res=lp.solve(f)
    print(None if res.status==2 else int(res.fun*100)/100,end=' ',flush=True)
   print()
