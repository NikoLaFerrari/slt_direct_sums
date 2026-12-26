from itertools import product,combinations,permutations
from collections import Counter,defaultdict
import struct
def bits(m):
 while m:
    x=m&-m;yield x.bit_length()-1;m^=x
def wc(m):return [format(j,'05b') for j in bits(m)]
def profile(u,n=5):
 return sum(1<<j for j,t in enumerate(combinations(range(n),2)) if len({v&sum(1<<i for i in t) for v in bits(u)})==4)
def neighbors(u,n=5):
 return {w:[j for j in range(n) if u>>(w^(1<<j))&1] for w in bits(u)}
def boundary(u,n=5):
 return sum(1<<w for w,q in neighbors(u,n).items() if len(q)==2)
def legal(u,n=5):
 h=u; out=[]
 while h:
    nb=neighbors(h,n)
    if all(len(x)>=2 for x in nb.values()):out.append((h,boundary(h,n),profile(h,n)))
    h=(h-1)&u
 return out
def examples():
 return {15:3014197647,16:next(m for m, in struct.iter_unpack("<I",open("zbits5-16.bin","rb").read()) if m.bit_count()==16 and boundary(m).bit_count()==5 and not any(len({v&sum(1<<i for i in t) for v in bits(m)})==8 for t in combinations(range(5),3)))}
 e={}
 with open('zbits5-16.bin','rb') as f:
    for m, in struct.iter_unpack('<I',f.read()):
        if any(len({v&sum(1<<i for i in t) for v in bits(m)})==8 for t in combinations(range(5),3)):continue
        e[m.bit_count()]=m
 return e
if __name__=='__main__':
 for k,u in examples().items():
    print(k,u,wc(u),neighbors(u))
    shapes=legal(u)
    print(len(shapes),Counter((x.bit_count(),y.bit_count(),z.bit_count()) for x,y,z in shapes))
    print('forced pairs',{w:list(bits(__import__('functools').reduce(int.__and__,[z for x,y,z in shapes if x>>w&1]))) for w in bits(u)})
    pairs=[((a,b,c),(v,w,d)) for (a,b,c),(v,w,d) in combinations(shapes,2) if not(b&~v or w&~a)]
    print('pairs',len(pairs),Counter(((a|b).bit_count(),(a&b).bit_count()) for (_,_,a),(_,_,b) in pairs))
