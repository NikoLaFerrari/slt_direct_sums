from satinspect import *
import sys
for m in map(int,sys.argv[1:]):
 s=legal(m);print(m,wc(m));print('T',[(i,x) for i,x in enumerate(combinations(range(5),3)) if tt(m)>>i&1]);
 for w,p in neighbors(m).items():
    if len(p)!=2:continue
    print(w,p,end=' ')
    opts=[(j,[x for x,y,z in s if x>>w&1 and not (z>>j&1)]) for j in bits(profile(m))]
    for j,S in opts:
        if len(S)<=3:print('J',j,[(x,x.bit_count(),boundary(x).bit_count(),profile(x).bit_count(),tt(x).bit_count()) for x in S],end=' ')
    print()
