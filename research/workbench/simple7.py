from cubeLP import LP,E
import numpy as np
from scipy.sparse import hstack,vstack,csr_matrix
from scipy.optimize import linprog
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options detected.*')
def build(mode='as',filename='qgenout4.txt'):
 lp=LP();x,le,eq=lp.x,lp.le,lp.eq
 kset=range(8)
 def v(name,k):return x(name,k) if 0<=k<=7 else E()
 p,m,D,A,N,I,J,e,U,u,V,C=[(lambda k,n=n:v(n,k) if n not in 'UIueVJC' or (n=='C' and k in (4,5)) or (n in 'UuV' and k<7) or (n in 'IeJ' and k>0) else E())for n in ('p','m','D','A','N','I','J','e','U','u','V','C')]
 def N(k):return p(k)+D(k)
 def W(k):return A(k)+D(k)
 def M(k):return x('M',k)
 for k in kset:
    if k<4:eq(m(k),m(7-k),'mirror',k)
    le(A(k),D(k),'extra',k)
    le(A(k),p(k),'multi',k)
    le(m(k),p(k),'nonempty',k)
    le(I(k),e(k)+J(k),'intersections',k)
    le(I(k),3*(N(k)-m(k)),'actual cap',k)
    le(k*N(k),2*I(k)+U(k-1),'flips',k)
    le(k*p(k),2*e(k)+u(k-1),'proj flips',k)
    le(k*A(k),2*e(k)+V(k-1),'multi missing',k)
    le(2*(e(k)+J(k)-I(k)),U(k-1),'disjoint',k)
    le((6-k)*(p(k)-A(k))-(C(5) if k==5 else 0),u(k)-V(k),'inert',k)
    le((5-k)*W(k)-(C(4) if k==4 else 0),U(k)-u(k)+V(k),'active',k)
    le((5-k)*A(k)-(C(4) if k==4 else 0),V(k),'multi active',k)
    le(V(k),u(k),'active inclusion',k)
    le(u(k),U(k),'inclusion',k)
    if 'a'in mode:
        le(k*p(k)-2*e(k)+e(k)+J(k)-I(k),u(k-1),'star flip gap',k)
        le(e(k)+J(k)-I(k),V(k-1),'extra gap',k)
        le(k*p(k)-2*e(k)+k*A(k)-2*e(k),U(k-1),'double cost',k)
        le(V(k),(7-k)*A(k),'multi cap',k)
        le(u(k)-V(k),(7-k)*(p(k)-A(k)),'single cap',k)
        le(U(k)-u(k),(7-k)*D(k),'excess cap',k)
    if k in (4,5):
        le(C(k),W(k) if k==4 else p(k)-A(k),'critical',k)
        le(C(k),N(k)-m(k)+M(k),'marked',k)
        le(M(k),m(k),'mark max',k)
        le(M(k),C(k),'mark min',k)
 for t in (0,1):
    rank=3-t
    def g(i,j):return x('g',t,i,j) if 0<=i and 0<=j and i+j<=rank else E()
    def h(k,j):return x('h',t,k,j) if 0<=j<=min(k,rank) else E()
    def G(fn):return sum(fn(i,j)*g(i,j) for i in range(rank+1) for j in range(rank+1-i))
    def H(k,fn):return sum(fn(j)*h(k,j) for j in range(min(k,rank)+1))
    row=D if t else p
    if not t:eq(g(0,0),1,'constant')
    for i in range(rank+1):
        for j in range(rank+1-i):
            if i:le(i*g(i,j),(8-i-j)*g(i-1,j),'down flag',t,i,j)
            if j:le(j*g(i,j),(8-i-j)*g(i,j-1),'down sign',t,i,j)
    for k in kset:
        if not t:eq(h(k,0),m(k),'support',k)
        eq(row(k),H(k,lambda j:1),'sum',t,k)
        le(J(k) if t else e(k),H(k,lambda j:j),'local edge',t,k)
        for j in range(1,min(k,rank)+1):
            le(j*h(k,j),(k+1-j)*h(k,j-1),'down local',t,k,j)
    eq(G(lambda i,j:1),sum(row(k) for k in kset),'total',t)
    le(sum((J(k) if t else e(k)) for k in kset),G(lambda i,j:j),'sign total',t)
    le(sum((I(k)+U(k)-e(k)-u(k) if t else e(k)+u(k)) for k in kset),G(lambda i,j:i+j),'cost total',t)
    for d in range(1,rank+1):
        le(sum(H(k,lambda j:int(j>=d)) for k in kset),G(lambda i,j:int(j>=d)),'quota',t,d)
 le(12*M(4),e(3),'forced edges')
 le(8*M(4),p(3),'forced3')
 le(4*M(5),A(2),'forced2')
 le(4*M(5),e(2),'forced edges2')
 le(4*M(5),J(2),'forced extra2')
 ks=range(6)
 def z(k):return x('z',k)
 def c(k):return x('c',k)
 def y(k):return x('y',k)
 eq(sum(z(k) for k in ks),M(5),'marked total')
 eq(sum(c(k) for k in ks),C(5),'critical total')
 le(sum(y(k) for k in ks),p(5)-C(5),'other total')
 le(8*sum((5-k)*z(k) for k in ks),U(2),'five lifts')
 le(sum(k*c(k) for k in ks),2*e(5),'free flips')
 for k in ks:
    le(z(k),c(k),'one',k)
    le((k+1)*z(k),c(k)+y(k),'min size',k)
    le((1<<k)*z(k),c(k)+(1<<k)*y(k),'pure size',k)
    if k>=3:le((2 if k==3 else k)*z(k),y(k),'mixed',k)
 le(2*N(4)-W(4)-C(4)+m(4)-M(4),U(4)+e(3)-12*M(4),'isolate4')
 data=np.loadtxt(filename,dtype=np.int32)
 n,ip,L,eL,U0,UU0,ell,j,mark,zz,Q,E0,loss,maxE=data.T
 star=U0+UU0
 if 's'in mode:
    # allow unrestricted within any pair color of size 11
    b=[0,0,1,2,4,5,7,9,10,12,14,16]
    for i in range(12,17):b.append(max(b[t]+b[i-t] for t in range(1,i)))
    eLall=maxE+loss
    loss=np.maximum(0,eLall-np.asarray(b)[L])
 # temporary U0 used in star depends on pre-max loss. U0= max(4n-2ip+loss, incoming)
 if 'd'in mode:loss=loss*0
 U0=4*n-2*ip+np.maximum(j*(n-8),loss);star=U0+UU0
 vecs=[]
 def put(a,b,tag,equals=False):
    vecs.append((a,b,tag))
    if equals:vecs.append((-a,-b,tag+' neg'))
 put(m(4),np.ones(len(n)), 'count',True)
 put(p(4),n,'rows',True)
 put(e(4),ip,'edges',True)
 put(M(4),mark,'marked',True)
 put(E(),j-zz,'balance',True)
 put(D(4)-C(4),-Q,'required')
 bonus=8*(zz==4)+(ip==0)*(1-mark)
 put(U(3)-3*N(3)+W(3),bonus,'inactive')
 put(u(3)-3*p(3)+A(3),bonus,'inactive2')
 put(A(4),L,'labels')
 put(J(4),eL,'intersections')
 ex=D(4)-A(4)
 coeff=12 if 'r'in mode else 8
 put(3*V(3)+coeff*ex,3*(UU0+loss),'cut extra')
 put(3*U(3)+coeff*ex,3*(star+loss),'cut upper')
 put(u(3),U0,'cut proj')
 put(ex,E0,'extra')
 put(3*(e(4)-J(4))+coeff*ex,3*loss,'j loss')
 put(12*A(4)-3*J(4)+coeff*ex,3*(4*L-maxE),'cap')
 put(12*N(4)-6*I(4)+4*ex,3*(4*n-2*ip+UU0+2*loss),'true')
 if 'b'in mode:
    b2=24*(zz==4)-12*(ip>0)*(1-mark)
    gap=3*(p(3)-8*M(4))-e(3)+12*M(4)
    put(3*(u(3)-3*p(3)+A(3))-gap,b2,'bonusHighUp')
    put(3*(U(3)-3*N(3)+W(3))-gap,b2,'bonusHighU')
 start=len(lp.rows)
 d=[]
 for a,b,tag in vecs:
    lp.rows.append(-a);lp.names.append(('loc '+tag,));d.append(b)
 return lp,start,np.array(d,dtype=np.int32).T
from exsolve import solve
if __name__=='__main__':
 for mode in ('a','ar','as','asr','asrd','asrb'):
    P=build(mode)
    skip=('loc extra','loc cap','loc true','loc j loss')
    print(mode,solve(P,skip),flush=True)

