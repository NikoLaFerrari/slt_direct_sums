from ex7layer import *
def force(r,s,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[r[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 t=7
 def z(j):return x('z',j)
 def Z(j):return x('L',0,j)
 def Y(j):return x('Q',0,j)
 eq(sum(z(j) for j in range(5)),M(4),'marked')
 forces=sum(j*z(j) for j in range(5))
 le(8*forces,s['up'](3),'forced lifts')
 le(24*M(4)-s['A'](3),s['up'](3),'projected lifts')
 # for each active full face, pointwise lower degree of 3 or 2
 le(forces,s['x']('nfacets'),'incoming')
 le(C(4)-s['U'](3),1000*M(4),'triv')
 # Each forced lift is a shattering triple in an exact opposite X slice at support k4
 le(forces,s['L']['h'](4,3)+4*s['m'](4),'unneeded')
 # Stronger upper projection e ≤ 8(4-ell)+sum_{lift} (n-8) applied to marked S
 # refine later
 if s['q']['partner']==2:
    L=sum(Z(j) for j in range(5))
    Q=sum(Y(j) for j in range(5))
    le(L,A(4),'L')
    le(C(4),A(4)+L,'cL')
    le(p(4)-Q,N(4)-C(4),'cost')
    for j in range(5):
        le(Y(j),Z(j),'ql',j)
        le(Z(j),11*z(j),'lmax',j)
        if j<4:le(Y(j),8*z(j),'qmax',j)
        # Each i not forced gives at least Q/2 pairs in L. All edges for unforced and j forced.
    if 'a'in mode:
        le(sum((4-j)*Y(j) for j in range(5)),2*J(4),'Q edge')
        for j,u in enumerate((5,5,6,8,11)):
            le(Y(j),u*z(j),'qmax2',j)
    if 'u'in mode:
        # x=0 mean all Q, x>=1 mandatory flips unforced
        le(3*Q,24*M(4)+3*z(4),'qmax3')
 return locals()
def full4(*args):
 lp,r,s=full3(*args)
 r['B']=force(r,s,args[4]);s['B']=force(s,r,args[4])
 return lp,r,s
if __name__=='__main__':
 for mode in sys.argv[1:]:run3(mode,full4)
