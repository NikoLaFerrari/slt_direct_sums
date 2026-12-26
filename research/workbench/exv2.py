from excolor2 import *
def local5(o,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[o[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 z,c,y=[o['tight'][k] for k in ('z','c','y')]
 for j in range(6):
    k=5-j
    le(z(j),c(j),'z positive',j)
    le((k+1)*z(j),c(j)+y(j),'z minimum',j)
    if k:le((1<<k)*z(j),c(j)+(1<<k)*y(j),'z full',j)
    if j<2:le(k*z(j),y(j),'z holes',j)
    if j==2:le(2*z(j),y(j),'z twonon')
    if j==2:le(3*c(j),16*y(j),'z many')
 le(ip(5),2*p(5)+3*(m(5)-M(5))-4*M(5)+4*(o["f5"]["forces"]-3*M(5))+8*(p(5)-C(5)),"five edges")
 return locals()
def full9(*args):
 lp,r,s=full8(*args)
 r['local5']=local5(r,args[4]);s['local5']=local5(s,args[4])
 return lp,r,s

