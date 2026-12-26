from satinspect import *
def prune(s,d=2):
 while True:
    q=sum(1<<w for w in bits(s) if sum((s>>(w^(1<<j)))&1 for j in range(5))>=d)
    if s==q:return s
    s=q
from functools import lru_cache
prune=lru_cache(None)(prune)
groups=[tuple(sum(1<<w for w in range(32) if w&k==v) for v in range(32) if v&~k==0) for k in range(32) if k.bit_count()==2]
def pure(s):
 return all(onion(prune(s&~f) for f in g)==s for g in groups)
if __name__=='__main__':
 ctr=Counter();ttt=[]
 for ln in open('verified-planes.txt'):
    t,m=map(int,ln.split())
    if pure(m):
        ctr[t]+=1
        ttt.append((t,m))
 print(ctr,ttt[:23])
