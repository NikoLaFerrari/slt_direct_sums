from excepair import *
from math import comb

def new(lp,q,v,mode):
 x,le,eq,H,hh,hs,K,t,N,C,U,W,I,wu=[q[z] for z in ('x','le','eq','H','h','hs','K','t','N','C','U','W','I','wu')]
 assert t==7
 labels=q['labels']
 def p(k):return x('p',k)
 def D(k):return N(k)-p(k)
 def A(k):return W(k)-D(k)
 def ip(k):return x('ip',k) if k else E()
 def up(k):return x('up',k) if 0<=k<t else E()
 def L(k):return x('Lpr',k) if k else E()
 def J(k):return x('J',k) if k else E()
 def m(k):return H(k,0,0,0,0)
 def h(k,d,xt=0):return H(k,0,d,0,xt)
 def P(k,d):return x('Hp',k,d) if 0<=d<=min(k,3) else E()
 def Z(k,d):return x('Z',k,d) if 0<=d<=min(k,2) else E()
 def M(k):return x('M',k,0,0,int(k==4),0)
 def revM(k):return v['x']('M',k,0,0,int(k==4),0)
 def UA(k):return x('Ua',k) if 0<=k<t else E()
 def UU(k):return x('UU',k) if 0<=k<t else E() # projected active incidences on multi-X words
 def GG(A,d,xt):return x('gK',A,d,xt) if min(A,d)>=0 and A+d+xt<=3 else E()
 views=[]
 for k in K:
    le(p(k),N(k),'proj',k)
    le(A(k),D(k),'multi',k)
    le(0,A(k),'nonneg',k)
    le(A(k),p(k),'bound',k)
    le(D(k),hs(k,lambda j,d,f,e:e),'x deletion',k)
    le(U(k),(t-k)*D(k)+up(k),'Um',k)
    le(up(k),U(k),'up',k)
    le(UA(k),U(k),'Ua max',k)
    le(UA(k),(t-k)*W(k),'UaW',k)
    le(U(k)-UA(k),(t-k)*(N(k)-W(k)),'UaWm',k)
    le(UU(k),UA(k),'UUu',k)
    le(UU(k),(t-k)*A(k),'UU max',k)
    eq(up(k),U(k)-UA(k)+UU(k),'UU count',k)
    le(UA(k)-UU(k),(t-k)*D(k),'Ua extra',k)
    if labels:
        le(D(k),(labels-1)*A(k),'hlev',k)
        le(UA(k),labels*UU(k),'Ua bound',k)
    le((6-k)*(N(k)-W(k))-wu(k,0),U(k)-UA(k),'us',k)
    le((5-k)*W(k)-wu(k,1),UA(k),'um',k)
    if k<=3:le((5-k)*A(k),UU(k),'um2',k)
    if k==4:
        le(2*UU(k),6*(W(k)-wu(k,1)),'UM cr',k)
    if k==5:
        le(wu(k,0),p(k)-A(k),'forced crit',k)
    eq(k*p(k)+L(k),2*ip(k)+up(k-1),'flip count',k)
    le(L(k),ip(k),'L proj',k)
    le(I(k),ip(k)+J(k),'J dim',k)
    le(J(k),I(k),'Jmax',k)
    le(k*p(k)-2*ip(k)-k*(p(k)-A(k)),UU(k-1),'active boundary',k)
    le(2*ip(k)-2*I(k)+2*J(k),UA(k-1)+U(k-1)-UA(k-1),'no common',k)
    if 'z' in mode:
        eq(p(k),sum(P(k,d) for d in range(4)),'grade',k)
        eq(D(k),sum(Z(k,d) for d in range(3)),'K grade',k)
        eq(P(k,0),m(k),'proj supports',k)
        le(ip(k),sum(d*P(k,d) for d in range(4)),'p sign',k)
        le(J(k),sum(d*Z(k,d) for d in range(3)),'K sign',k)
        for d in range(1,4):
            le(d*P(k,d),(k+1-d)*P(k,d-1),'p down',k,d)
            le(d*Z(k,d),(k+1-d)*Z(k,d-1),'K down',k,d)
        if labels:le(Z(k,0),(labels-1)*m(k),'K cap',k)
    if k in (3,2):
        le((1<<k)*revM(t-k),p(k),'forced',k)
        if k==2:le(4*revM(5),A(k),'x active',k)
    # Bound using one partner label when inert J is binary
    if k==4 and 'f' in mode and v['partner']:
        z=v['partner']
        le(wu(4,1),(15+11*(z-1))*M(4),'c bound')
        le(wu(4,1),z*p(4),'c bound p')
    if k==4 and 'b' in mode:
        qf=x('nfacets')
        le(24*revM(4)-A(3),8*qf,'nfacets')
        le(qf,4*m(4),'all fac')
        le(p(4)+qf,15*m(4),'n fac 15')
        le(3*ip(4)+5*qf,84*m(4),'n fac 28')
        le(3*ip(4)+7*qf,88*m(4),'n fac 28b')
 if 'z'in mode:
    for xt in range(2):
        g=[(a,d,GG(a,d,xt)) for a in range(4) for d in range(4-xt-a)]
        for a,d,u in g:
            if a:le(a*u,(t+1-a-d)*GG(a-1,d,xt),'p gdown f',a,d,xt)
            if d:le(d*u,(t+1-a-d)*GG(a,d-1,xt),'p gdown s',a,d,xt)
            if labels and xt:le(u,(labels-1)*GG(a,d,0),'p gdown x',a,d,xt)
        L=Z if xt else P
        eq(sum(u for a,d,u in g),sum(L(k,d) for k in K for d in range(4)),'gsum',xt)
        for d0 in range(4-xt):
            for cut in list(range(3-xt))+[t]:
                le(sum(L(k,d) for k in K if k<=cut for d in range(d0,4)),sum(u for a,d,u in g if d>=d0 and a+d<=cut),'Quot',xt,d0,cut)
        le(sum(J(k) if xt else ip(k) for k in K),sum(d*u for a,d,u in g),'ip sum',xt)
        if xt:le(sum(I(k)+U(k)-ip(k)-up(k) for k in K),sum((a+d)*u for a,d,u in g),'x moves')
        else:le(sum(ip(k)+up(k) for k in K),sum((a+d)*u for a,d,u in g),'p moves')
    eq(GG(0,0,0),1,'prcon')
 return locals()

def full(*args):
 lp,q,v=both(*args)
 r=new(lp,q,v,args[4]);s=new(lp,v,q,args[4])
 return lp,r,s
def cfgs():
 return [(),(4,4,2,2),(4,3,2,2),(3,3,2,2),(3,3,3,3),(3,4,3,2),(2,3,3,2)]
def runtest():
 for mode in sys.argv[1:]:
    print(mode,[(cfg,full(7,0,0,0,mode,*cfg)[0].solve().status) for cfg in cfgs()],flush=True)
if __name__=='__main__':runtest()
