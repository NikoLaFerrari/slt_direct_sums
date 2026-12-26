from exlab3 import *
def color(o,o2,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[o[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 t=7
 gK,I,K=o['GG'],o['I'],o['K']
 l=o['labels']
 groups=sorted(set(tuple(map(int,line.split()[:4])) for line in Path('hgenout.txt').read_text().splitlines() if int(line.split()[5])==0))
 best={}
 for z,n,i,q in groups:
    k=(z,n);best[k]=max(q,best.get(k,-1))
 g=[(z,n,i,q,x('cc',z,n,i)) for z,n,i,q in groups if not any((z,n,i,w) in groups for w in range(q+1,12))]
 g=[u for u in g if not any(v[0]==u[0] and v[2]*u[1]>=u[2]*v[1] and v[3]*u[1]>=u[3]*v[1] and (v[2]*u[1]>u[2]*v[1] or v[3]*u[1]>u[3]*v[1] or v[1]<u[1]) for v in g)]
 def sumg(z,idx):return sum((a[-1]*a[idx] if idx else a[-1]) for a in g if a[0]==z)
 def sumz(idx):return sum(sumg(z,idx) for z in range(5))
 def B(z):return x('budget',z)
 eq(sumz(1),A(4),'color parts')
 eq(sum(B(z) for z in range(5)),o['D'](4)-A(4),'extra levels')
 le(sumz(2),J(4),'colors J')
 le(J(4),sumz(2)+sum(4*B(z) for z in range(5)),'colors J2')
 le(C(4)-o['D'](4),sumz(3)+sum((4-z)*B(z) for z in range(5)),'col Q')
 for z in range(5):
    m0=o['B']['z'](z)+(m(4)-M(4) if not z else E())
    le(sumg(z,1),15*m0,'col cap',z)
    if l:le(B(z),max(0,l-2)*sumg(z,1),'B cap',z)
 return locals()
def full8(*args):
 lp,r,s=full7(*args)
 r['col']=color(r,s,args[4]);s['col']=color(s,r,args[4])
 return lp,r,s

