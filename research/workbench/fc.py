from collections import Counter,defaultdict
from aalast import *
def getpairs():
 T=defaultdict(list)
 for l in open('famall.txt'):
    x,y,z=map(int,l.split());T[x].append((y,z))
 return T
if __name__=='__main__':
 for x,ps in getpairs().items():
    g=[f for f in maps() if image(x,f)==x]
    print(x,len(g), len({y for y,z in ps}),len({z for y,z in ps}))
    d=Counter(x&~(y|z) for y,z in ps)
    print('private',len(d),Counter(m.bit_count() for m in d),d[0], 'min',sorted((m for m in d if not any(n!=m and n&m==n for n in d)))[:18]);
    print('owned by y only',Counter((y&~(x|z)).bit_count() for y,z in ps))
    counts=Counter(x&(y|z) for y,z in ps)
