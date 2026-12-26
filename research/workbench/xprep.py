from pentagon import *
from pathlib import Path
idx={w:i for i,w in enumerate(bits(u))}
def trans(m):return sum(1<<idx[w] for w in bits(m))
with open('pentagon-data.txt','w') as f:
 for x,b,j in sorted(S,key=lambda t:(t[2].bit_count(),t[0])):
    m3=sum(1<<w for w,s in neighbors(x).items() if len(s)==3)
    print(trans(x),trans(b),trans(m3),j,(X.index(x) if x in X else -1),file=f)
with open('pentagon-start.txt','w') as f:
 for p in sorted(set(map(canon,part(5)))):
    for q in part(5):
       if len(set(zip(p,q)))<5:continue
       if len(set(p))>len(set(q)):continue
       print(*p,*q,file=f)
