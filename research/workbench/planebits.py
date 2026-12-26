from ubits import *
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import numpy as np
from itertools import chain
def go(u,cap=1023,inte=True):
 ss=legal(u)
 n=len(ss)
 ci=[(z&cap).bit_count() for x,y,z in ss]+[-3*int(cap>>i&1) for i in range(10)]
 data=[];rhs=[]
 def cons(pairs,r=0):
    data.extend((len(rhs),j,q) for j,q in pairs)
    rhs.append(r)
 for i in bits(cap):
    cons([(n+i,1)]+[(j,-1) for j,(x,y,z) in enumerate(ss) if z>>i&1])
 nbs=[{w:len(d) for w,d in neighbors(x).items()} for x,y,z in ss]
 for a,d in neighbors(u).items():
    col=[j for j,(x,y,z) in enumerate(ss) if x>>a&1]
    cons([(j,-1) for j in col], -({2:4,3:2,4:1,5:1}[len(d)]))
    if len(d)==2:
        for i in range(10):
           cons([(j,-1) for j in col if not ss[j][2]>>i&1],-1)
    if len(d)>2:
        # minimum four occurrences if all but at most one have degree two
        cons([(j,-(1 if nbs[j][a]==2 else 2 if nbs[j][a]==3 else 4)) for j in col],-4)
        for t in (2,3):
            s=len(ci);ci.append(0)
            for j in col:
                if nbs[j][a]<=t:cons([(j,1),(s,-4)])
            cons([(s,5-t)]+[(j,-1) for j in col])
 ii,jj,v=zip(*data)
 A=coo_matrix((v,(ii,jj)),shape=(len(rhs),len(ci))).tocsr()
 res=milp(ci,integrality=int(inte),bounds=Bounds(0,[4]*n+[1]*(len(ci)-n)),constraints=LinearConstraint(A,-np.inf,rhs),options={'time_limit':30})
 print('ADJ',cap,len(ss),res.message,res.fun,flush=True)
 if res.x is not None:
    for j in range(n):
        if res.x[j]>.1:print(round(res.x[j],2),list(bits(ss[j][0])),list(bits(ss[j][1])),list(bits(ss[j][2])),flush=True)
if __name__=='__main__':
 for u in (38761302,38761303):
    go(u)
