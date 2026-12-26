from ex7force2 import *
def tight(r,s,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[r[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 t=7
 def z(j):return r['f5']['z'](j)
 def c(j):return x('z5c',j)
 def y(j):return x('z5y',j)
 eq(sum(c(j) for j in range(6)),C(5),'crit split')
 le(sum(y(j) for j in range(6)),p(5)-C(5),'c defect')
 for j in range(6):
    k=5-j
    le(c(j),[16,16,17,19,22,26][j]*z(j),'c max',j)
    if k:
        le(k*c(j),k*[0,0,8,16,22][j]*z(j)+((1<<k)-k-1)*y(j),'c noncrit',j)
    le(c(j)+y(j),26*z(j),'c cap',j)
 le(sum((5-j)*c(j) for j in range(6)),2*ip(5),'flip5')
 if 'l'in mode:
    # projection edges active along j forced have ≤(full face) selective cap
    pass
 return locals()
def full6(*args):
 lp,r,s=full5(*args)
 r['tight']=tight(r,s,args[4]);s['tight']=tight(s,r,args[4])
 return lp,r,s
if __name__=='__main__':
 for mode in sys.argv[1:]:run3(mode,full6)
