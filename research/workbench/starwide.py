from satinspect import *
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import numpy as np
from itertools import chain
def go(u,goal='J',inte=True,quiet=False):
 ss=legal(u)
 n=len(ss)
 mask=[x for x,y,z in ss]
 tri=[tt(x) for x in mask]
 forced=[]
 for x,y,z in ss:
    can={v:z for v in bits(y)}
    for t,b,c in ss:
        if not t&~x:
            for v in bits(t&y):can[v]&=c
    forced.append(onion(can.values()))
 seen={}
 for i,(l,q,j) in enumerate(ss):
    seen[i]=[(m,p) for m,(v,k,p) in enumerate(ss) if not v&~l]
 covers={}
 for v in bits(boundary(u)):
    for i in bits(profile(u)):
        if not any(j>>i&1 and x>>v&1 for x,y,j in ss):continue
        row=[k for k,L in enumerate(mask) if L>>v&1 and any(not z>>i&1 and mask[idx]>>v&1 for idx,z in seen[k])]
        covers[tuple(row)]=1
 data=[];rhs=[]
 ci=[j.bit_count() for x,y,j in ss]
 if goal=='weak':
    ci=[j.bit_count()-.5*(j&~f).bit_count() for (x,y,j),f in zip(ss,forced)]
 def cons(pairs,r=0):
    data.extend((len(rhs),j,q) for j,q in pairs)
    rhs.append(r)
 for row in covers:cons([(j,-1) for j in row],-1)
 for v,d in neighbors(u).items():
    col=[j for j,(x,y,z) in enumerate(ss) if x>>v&1]
    cons([(j,-1) for j in col], -({2:2,3:1,4:1,5:1}[len(d)]))
    if len(d)>2:
        s=len(ci);ci.append(0)
        for j in col:
            if ss[j][1]>>v&1:cons([(j,1),(s,-2)])
        cons([(s,2)]+[(j,-1) for j in col])
 for t in bits(tt(u)):
    cons([(i,1) for i in range(n) if tri[i]>>t&1],1)
 ii,jj,v=zip(*data)
 A=coo_matrix((v,(ii,jj)),shape=(len(rhs),len(ci))).tocsr()
 res=milp(ci,integrality=int(inte),bounds=Bounds(0,[2]*n+[1]*(len(ci)-n)),constraints=LinearConstraint(A,-np.inf,rhs),options={'time_limit':30})
 print('ADJ',u,goal,n,res.message,res.fun,flush=True)
 if res.x is not None and not quiet:
    for j in range(n):
        if res.x[j]>.1:print(round(res.x[j],2),list(bits(ss[j][0])),list(bits(ss[j][1])),list(bits(ss[j][2])),'forced',list(bits(forced[j])),flush=True)
if __name__=='__main__':
 for u in (38761302,38761303):go(u); go(u,'weak')
