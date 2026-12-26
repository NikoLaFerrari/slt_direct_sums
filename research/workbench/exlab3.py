from exgen2 import *
from pathlib import Path
def htest(o,o2,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[o[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 t=7
 gK,I,K=o['GG'],o['I'],o['K']
 l=o['labels']
 groups=sorted(set(tuple(map(int,line.split()[:4]+[line.split()[5],line.split()[7]])) for line in Path('hgenout.txt').read_text().splitlines()))
 best={}
 for z,n,i,q,tags,zh in groups:
    k=(z,n,i,tags,zh);best[k]=max(q,best.get(k,-1))
 g=[(z,n,i,q,t,zt,x('hh',z,n,i,t,zt)) for (z,n,i,t,zt),q in best.items()]
 def sumg(z,idx):return sum((a[-1]*a[idx] if idx else a[-1]) for a in g if a[0]==z)
 def sumz(idx):return sum(sumg(z,idx) for z in range(5))
 eq(sumz(1),N(4),'x layers4')
 eq(sumz(2),I(4),'x flip4')
 le(C(4),sumz(3),'x active4')
 le(sumz(4),4*m(4),'x cap4')
 eq(sumz(0),o['L']['h'](4,0),'x count4')
 for z in range(5):
    m0=o['B']['z'](z)+(m(4)-M(4) if not z else E())
    le(sumg(z,4),4*m0,'x capz',z)
    le(sumg(z,5),z*m0,'x capz1',z)
    le(sumg(z,4)-sumg(z,5),(4-z)*m0,'x capz2',z)
    if l:le(sumg(z,0),l*m0,'x countz',z)
 return locals()
def full7(*args):
 lp,r,s=full6(*args)
 r['ht']=htest(r,s,args[4]);s['ht']=htest(s,r,args[4])
 return lp,r,s
if __name__=='__main__':
 from exshow import show
 for cfg in [(),(3,3,3,3),(4,4,3,3),(3,3,3,2)]:
    z,c,lp,r,s=optimize('fwzbhda',cfg,full7,verbose=True)
    print('done',cfg,z,len(c))
    if z==0: show('fwzbhda',cfg,lambda *args:(lp,r,s))
