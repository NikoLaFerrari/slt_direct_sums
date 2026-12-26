from ubits import *
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import numpy as np
from itertools import chain
u=38761303
ss=legal(u)
adj=sum(1<<j for j,t in enumerate(combinations(range(5),2)) if u>>(sum(1<<i for i in t))&1)
def go(ss,cap,inte=True):
 n=len(ss)
 ci=[(z&cap).bit_count() for x,y,z in ss]+[-2*int(cap>>i&1) for i in range(10)]
 data=[];rhs=[]
 def cons(pairs,r=0):
    data.extend((len(rhs),j,q) for j,q in pairs)
    rhs.append(r)
 for i in bits(cap):
    cons([(n+i,1)]+[(j,-1) for j,(x,y,z) in enumerate(ss) if z>>i&1])
 for a in bits(u):
    col=[j for j,(x,y,z) in enumerate(ss) if x>>a&1]
    dep=[j for j in col if ss[j][1]>>a&1]
    # If any boundary occurrence, the total count must be at least two.
    # An auxiliary flag encodes presence of such occurrences.
    s=len(ci);ci.append(0)
    for j in dep:
        cons([(j,1),(s,-2)])
    cons([(s,2)]+[(j,-1) for j in col])
 ii,jj,v=zip(*data)
 A=coo_matrix((v,(ii,jj)),shape=(len(rhs),len(ci))).tocsr()
 res=milp(ci,integrality=int(inte),bounds=Bounds(0,[2]*n+[1]*(len(ci)-n)),constraints=LinearConstraint(A,-np.inf,rhs),options={'time_limit':30})
 print('ADJ',cap,len(ss),res.message,res.fun,flush=True)
 if res.x is not None:
    for j in range(n):
        if res.x[j]>.1:print(round(res.x[j],2),list(bits(ss[j][0])),list(bits(ss[j][1])),list(bits(ss[j][2])),flush=True)
if __name__=='__main__':
 for cap in [adj,1023^adj,1023]:
    go(ss,cap)
 go([t for t in ss if not t[2]&adj],1023^adj)
