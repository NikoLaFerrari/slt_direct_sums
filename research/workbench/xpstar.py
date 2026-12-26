from pentagon import *
from satinspect import onion
from functools import lru_cache
@lru_cache(None)
def cover(D):
 if not D:return 0
 u=D&-D
 return min(j.bit_count()+cover(D&~x) for x,y,j in S if x&u)
@lru_cache(None)
def coverstar(U,D):
 if not D:return 0
 u=D&-D
 return min(j.bit_count()+coverstar(U|x,(D&~x)|(y&~U)) for x,y,j in S if x&u)
def mincost(group,fun=coverstar):
 U=D=0
 for i in bits(group):
    x=X[i];y=boundary(x)
    U,D=U|x,(D&~x)|(y&~U)
 return cover(D) if fun==cover else coverstar(U,D)
if __name__=='__main__':
 for pat in [1,3,5,7,11,15,31]:
    print(pat,mincost(pat,cover),mincost(pat),flush=True)
 for p in sorted(set(map(canon,part(5)))):
    print(p,sum(mincost(s) for s in profile(p)))
