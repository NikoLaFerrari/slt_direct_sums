from itertools import *
from satinspect import *
for m in [255^3,240]:
 L=[]
 for x in range(1,256):
    if not (x&m):continue
    if not all(len(l)>=2 or not (m>>v&1) for v,l in neighbors(x,3).items()):continue
    j=profile(x,3);L.append((x,j))
 print(hex(m),len(L),Counter(p for x,p in L),'empty-cost',[(x,p) for x,p in L if not p])
 print([(x,p) for x,p in L if all(len(l)>=3 or not (m>>v&1) for v,l in neighbors(x,3).items())])
