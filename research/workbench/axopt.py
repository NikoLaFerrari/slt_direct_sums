from pathlib import Path
from collections import Counter
from math import floor
from ordflt import mind,bits
for q,g,a in [(3,3,12),(4,3,9),(4,4,11.25)]:
 data=[]
 for l in open('ordpr'+('34'if g==4 else '')+'.txt'):
    m,b,t,j,n,d,r=map(int,l.split()[:7]);p=float(l.split()[-2])
    if mind(bits(m))<2:continue
    data.append((m,b,t,j,n,d,r,p))
 for y,z in [(0,0),(2,1),(3,1.5),(4,2),(4,1),(1,2),(5,2.5)]:
    h=a+(y+6*z)/q
    usable=[(m,b,t,r,j,w) for m,b,t,j,n,d,r,p in data if p<=(w:=floor(j+h-y*b-z*t))]
    print(q,g,y,z,round(h,2),len(usable),sum(r for m,b,t,r,j,w in usable)//1000,sum(r*1.65**(w-20) for m,b,t,r,j,w in usable)//1000,sum(1 for m,b,t,r,j,w in usable if w>=3*j-6*b-2*t and r>=1000))
