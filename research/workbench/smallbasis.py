from cubeLP import *
from gen_sign import exact
from math import lcm
def compact(t,u,b,y,z,mode='g'):
 lp=LP();x,le,eq=lp.x,lp.le,lp.eq
 sig=signatures(b)
 levels=range(u+1); bits=range(b+1); deg=range(4)
 n=t+u+b+y+z
 assert 6<=n<=8
 p=y+z
 # T count u; further t ternaries and p compulsory positions
 pv=[2]*t+[2]*y+[3]*z
 def H(l,i):return x('h',l,i) if 0<=i<=min(3,t+p+b) else E()
 def h(l,j,d):return x('h',l,j,d) if 0<=d<=min(t+p,3-j) and 0<=j<=b else E()
 def W(l,fun):return sum((fun(j,d)*h(l,j,d) for j in bits for d in deg),E())
 def V(l,fun):return sum((fun(a,z)*x('V',l,k) for (a,z,v),k in sig.items()),E())
 def N(l):return W(l,lambda j,d:1)
 def U(l):return x('U',l) if 0<=l<u else E()
 def L(l):return x('L',l) if l else E()
 def I(l):return x('I',l) if l else E()
 def other(l):return x('S',l) if p+t else E()
 def ex(l):return (l-5)*N(l)+U(l)+V(l,lambda a,z:sum(i*v for i,v in enumerate(a)))+other(l)
 def D(l):return W(l,lambda j,d:min(l,3-d-j))
 eq(sum(N(l) for l in levels),1,'total')
 le(sum(U(l)+I(l) for l in levels),sum(D(l) for l in levels),'deletion')
 for l in levels:
  for j in bits:
   eq(sum(h(l,j,d) for d in deg),V(l,lambda a,z:z[j] if j<=3 else 0),'levels',l,j)
   for d in deg:
    if d:le(d*h(l,j,d),sum(pv[d-1:])*h(l,j,d-1),'hfree',l,j,d)
    if j:le(j*h(l,j,d),(b+1-j)*h(l,j-1,d),'hbits',l,j,d)
  le(p*N(l),other(l),'pure',l)
  le(other(l),(p+t)*N(l),'upper',l)
  le(other(l),2*W(l,lambda j,d:d),'aux',l)
  eq(l*N(l)+L(l),2*I(l)+U(l-1),'edges',l)
  le(L(l),I(l),'line',l)
  le(U(l),(u-l)*N(l),'up',l)
  le(0,ex(l),'surplus',l)
  le((1+l)*(I(l)-L(l)),l*ex(l),'forced',l)
  le(V(l,lambda a,z:sum(a[i] for i in bits if i+p+t+u<5)),0,'infeasible',l)
  le(V(l,lambda a,z:sum(max(0,5-l-i-p-t)*a[i] for i in bits)),U(l),'up need',l)
  le(V(l,lambda a,z:sum(max(0,5-u-i-p)*a[i] for i in bits)),other(l)-p*N(l),'free need',l)
  if 'f' in mode:
   den=lambda r:sum(comb(l,d) for d in range(min(l,r)+1))
   num=lambda r:sum(d*comb(l,d) for d in range(min(l,r)+1))
   M=lcm(*(den(r) for r in range(n-4)))
   def X(i,r):return x("X",l,i,r) if i+p+l-5<=r<=t+u+p+i-5 else E()
   for i in bits:
    eq(sum(X(i,r) for r in range(n-4)),V(l,lambda a,z:a[i]),'degree',l,i)
   eq(ex(l),sum(r*X(i,r) for i in bits for r in range(n-4)),'excess',l)
   le(M*(I(l)-L(l)),sum(num(r)*(M//den(r))*X(i,r) for i in bits for r in range(n-4)),'forest',l)
 return lp,locals()
if __name__=='__main__':
 from plusLP import profiles0
 ks=sorted({s for pair in profiles0() for s in pair[:2] if s[1]})
 for s in ks:
  lp,q=compact(*s,sys.argv[1])
  r=lp.solve()
  if r.status:print(''.join(map(str,s)),r.status,flush=True)

