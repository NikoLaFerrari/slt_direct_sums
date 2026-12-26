from ex7 import *
def mo(o,o2,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[o[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 partner=o['v']['partner']
 if 'h'in mode:
    le(o2['A'](3),8*(N(4)-C(4)),'not common')
    # if k3 multi, there is a f noncritical at opposite k4
    if partner:
        # at most partner critical per X-line
        le(C(4),partner*A(4),'c cap X')
        if partner==2:
            le(C(4),11*M(4)+A(4),'c cap 2')
            le(ip(4)-4*(N(4)-C(4)),J(4),'active pair edges')
            # q = X-lines where all critical
            le(p(4)-(N(4)-C(4)),11*M(4),'Q bound')
            if 's'in mode:le(p(4)-(N(4)-C(4)),99,'global pair cap')
            le(2*ip(4)-4*(N(4)-C(4)),o['I'](4),'flip upper')
        if partner==3:
            le(ip(4)-4*(N(4)-C(4)),o['I'](4),'share 3')
 if 'j'in mode:
    # distinct X labels at each missing projected flip
    for k in range(1,8):
        le(k*W(k)-2*o['I'](k)-o['U'](k-1)+UA(k-1),UA(k-1),'tt',k) # redundant
        # lower active X when missing projected
        le(2*(k*A(k)-2*ip(k)),UA(k-1),'double',k)
        # each active line pays d for its extensive unpaired sign flips
        le(k*(N(k)-p(k))-2*J(k),UA(k-1)-UU(k-1)+ip(k)-J(k)+J(k),'shift',k)
 if 'd'in mode:
    # pure binary cube bound weighted exact levels
    # at k=3 an extra level must miss at least one triple
    for k in range(1,8):
        # rank2 ordinary bits, cost slope ≤ k² /den2. any excess in top contributes 3.
        B=1+k+comb(k,2)
        le(B*o['I'](k),k*k*N(k)+(3*B-k*k)*comb(k,3)*m(k),'hbox',k)
 return locals()
def full2(*args):
 lp,r,s=full(*args)
 mo(r,s,args[4]);mo(s,r,args[4])
 return lp,r,s
def run3(mode,fun=full2):
 print(mode,[(cfg,fun(7,0,0,0,mode,*cfg)[0].solve().status) for cfg in cfgs()],flush=True)
if __name__=='__main__':
 for mode in sys.argv[1:]:run3(mode)
