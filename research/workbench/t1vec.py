from satinspect import *
from itertools import combinations
import sys

def compact(s):
 return [x for x in set(s) if not any(t<x for t in s)]
def inspect(m):
 S=legal(m);P=list(bits(profile(m)));T=list(bits(tt(m)))
 kI={i for i in range(len(S))}
 tip=[w for w,z in neighbors(m).items() if len(z)==2];minor=[w for w,z in neighbors(m).items() if len(z)<=3]
 A=compact([frozenset(i for i,(x,y,j) in enumerate(S) if x>>w&1 and not (j>>z&1)) for w in tip for z in P]);
 B=compact([frozenset(i for i,(x,y,j) in enumerate(S) if x>>w&1 and not (tt(x)>>z&1)) for w in minor for z in T]);
 forced=set(e for x in A if len(x)==1 for e in x)
 print(m,len(S),len(tip),'options',','.join(str(z) for z in sorted(map(len,A))[:15]),len(B),'FORCE',sorted(S[e][2].bit_count() for e in forced),flush=True)
if __name__=='__main__':
 for l in open('orbit5.txt'):
    t,m,*_=map(int,l.split());
    if t!=1:continue
    inspect(m)
