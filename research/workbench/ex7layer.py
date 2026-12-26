from ex7more import *
def layers(r,s,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[r[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 t=7
 gK,I,K=r['GG'],r['I'],r['K']
 labels=r['labels']
 def g(a,d):return x('Lgs',a,d) if 0<=a<=3 and 0<=d<=3-a else E()
 def h(k,d):return x('Lhs',k,d) if 0<=k<=t and 0<=d<=min(k,3) else E()
 def gs(fn):return sum(fn(a,d)*g(a,d) for a in range(4) for d in range(4-a))
 def hs(k,fn):return sum(fn(d)*h(k,d) for d in range(4))
 if labels and 'g'in mode:eq(g(0,0),labels,'Lx count')
 elif labels:le(g(0,0),labels,'Lx upper')
 for a in range(4):
    for d in range(4-a):
        if a:le(a*g(a,d),(t+1-a-d)*g(a-1,d),'Lflags',a,d)
        if d:le(d*g(a,d),(t+1-a-d)*g(a,d-1),'Lsigns',a,d)
        if labels:le(g(a,d),labels*gK(a,d,0),'Lretained',a,d)
 # h3 total ≤ h3 projected. further: filtered by signs low or high?
 le(gs(lambda a,d:int(a+d==3)),sum(gK(3-d,d,0) for d in range(4)),'Ltop')
 if 't'in mode: # justify by direct-sum saturation per support over (flags + sign) order? test only
    for v in range(4):
        le(gs(lambda a,d:int(a+d==3 and d>=v)),sum(gK(3-d,d,0) for d in range(v,4)),'Ltopd',v)
 eq(gs(lambda a,d:1),sum(N(k) for k in K),'Ltotal')
 le(sum(I(k)+U(k) for k in K),gs(lambda a,d:a+d),'L degree')
 le(sum(I(k) for k in K),gs(lambda a,d:d),'L sign')
 for k in K:
    eq(hs(k,lambda d:1),N(k),'L count',k)
    le(I(k),hs(k,lambda d:d),'L local edge',k)
    le(m(k),h(k,0),'L supports',k)
    le(h(k,3),r['P'](k,3),'L at 3',k)
    for d in range(4):
        if d:le(d*h(k,d),(k+1-d)*h(k,d-1),'L hdown',k,d)
        if labels:le(h(k,d),labels*r['P'](k,d),'L stay',k,d)
    if k==4 and s['q']['partner']:
        z=s['q']['partner']
        le(h(k,0),z*M(4)+N(4)-C(4),'Lcrit',k)
 for v in range(4):
    for cut in list(range(3))+[t]:
        le(sum(h(k,d) for k in K if k<=cut for d in range(v,4)),gs(lambda a,d:int(a+d<=cut and d>=v)),'L quota',v,cut)
 return locals()
def full3(*args):
 lp,r,s=full2(*args)
 r['L']=layers(r,s,args[4]);s['L']=layers(s,r,args[4])
 return lp,r,s
if __name__=='__main__':
 for mode in sys.argv[1:]:run3(mode,full3)
