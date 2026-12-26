from ex7tight import *
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
from functools import reduce
from itertools import chain
from time import perf_counter as clock
def prep():
 data=np.loadtxt('qquad.txt',dtype=np.int32)
 n,ip,L,eL,U,UU,ell,j,m,z,Q,E0,_=data.T
 # cols: #supports,p,ip,marked ; L≤A, L≥C-A, eL≤J, U≤up3, UU≤UU3, U+UU≤U3, ell>=bound, j=opposite, z<= local, Q>=min
 return np.ascontiguousarray(np.array([np.ones(len(n)),n,ip,m,L,-L,eL,U,UU,U+UU,-ell,j,z,-Q],dtype=np.float64).T)
def target(r,s,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[r[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 t=7
 return [m(4),p(4),ip(4),M(4),A(4),A(4)-C(4),J(4),up(3),UU(3),U(3),-x('nfacets'),s['B']['forces'],r['B']['forces'],N(4)-C(4)-p(4)]
def separate(d,v,known):
 opt={ 'threads':1}
 F={0,1,2,3,11}
 for i in range(150):
    mat=d[sorted(known)]
    res=linprog(-v,A_ub=mat,b_ub=np.zeros(len(mat)),bounds=[(-1,1 if j in F else 0) for j in range(len(v))],method='highs',options=opt)
    if res.status:raise ValueError(res.message)
    if res.fun>=-1e-6:return None
    y=d@res.x
    if y.max()<1e-7:
        fr=[Fraction(float(z)).limit_denominator(10000) for z in res.x]
        mul=lcm(*(z.denominator for z in fr))
        a=np.array([int(z*mul) for z in fr])
        if (d@a).max()>1e-7 or a@v<1e-6:
            print('not exact');return None
        return tuple(a.tolist())
    known.add(int(y.argmax()))
    if i<10:known.update(int(k) for k in np.argpartition(y,-4)[-4:] if y[k]>1e-5)
 raise Exception('did not solve')
def optimize(mode,cfg,func=full6,limit=60,verbose=False):
 lp,r,s=func(7,0,0,0,mode,*cfg)
 d=prep()
 vv=[target(r,s,mode),target(s,r,mode)]
 targets=[t for t,q in zip(vv,[s,r]) if q['q']['partner']==2]
 cost=sum(o['N'](k) for k in range(8) for o in (r,s))
 known={0}
 cuts=[]
 for step in range(limit):
    z=lp.solve(cost)
    if verbose:print('step',step,z.status,z.fun,flush=True)
    if z.status:return z.status,cuts,lp,r,s
    added=False
    for t in targets:
        v=np.array([zz(z.x) for zz in t])
        w=separate(d,v,known)
        if w and w not in cuts:
            for a in targets:
                lp.le(sum(l*k for l,k in zip(a,w)),0,'cut',w)
            cuts.append(w);added=True
            if verbose:print(w,flush=True)
    if not added:
        if verbose:print('v',v,flush=True)
        return z.status,cuts,lp,r,s
 raise ValueError('limit')
if __name__=='__main__':
 for cfg in [(4,4,2,2),(4,3,2,2),(3,3,2,2)]:
    status,cuts,*_=optimize('gfwzbhda',cfg,verbose=True)
    print('done',cfg,status,len(cuts),flush=True)
