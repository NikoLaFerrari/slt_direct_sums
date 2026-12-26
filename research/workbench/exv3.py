from exv2 import *
def local3(o,o2,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[o[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 t=7
 gK,I,K=o['GG'],o['I'],o['K']
 l=o['labels']
 R=o2['M'](4);S=o2['M'](5)
 le(12*R,ip(3),'full3')
 le(12*R,I(3),'full3I')
 le(4*S,ip(2),'full2')
 le(8*S,I(2),'full2I')
 le(4*S,J(2),'full2J')
 le(3*p(3)-A(3)+8*o2['B']['z'](4),up(3),'more up')
 le(3*N(3)-W(3)+8*o2['B']['z'](4),U(3),'more U')
 return locals()
def full10(*args):
 lp,r,s=full9(*args)
 r['local3']=local3(r,s,args[4]);s['local3']=local3(s,r,args[4])
 return lp,r,s

