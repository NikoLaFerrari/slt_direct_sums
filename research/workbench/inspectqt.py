from satinspect import *
from pathlib import Path
from sys import argv
def load(k='QT'):
  sizes=[4 if c in 'QU' else 3 for c in k]
  for ln in open('tt'+k+'.log'):
    name,ret,*rest=ln.split()
    if ret!='10':continue
    u=int(name.split('-')[-1])
    model=Path('tt-proof',name,'model').read_text().splitlines()
    yes={int(x) for l in model if l.startswith('v ') for x in l.split()[1:]}
    d={};idx=1
    for h in product(*(range(n) for n in sizes)):
        v=0
        for w in bits(u):
            if idx in yes:v|=1<<w
            idx+=1
        d[h]=v
    assert u==onion(d.values())
    yield u,d
if __name__=='__main__':
 for u,d in load(argv[1] if len(argv)>1 else 'QT'):
    n,t,w,z,D=score(d)
    print(u,t,profile(u).bit_count(),n,z,w,D[0][0],D[1][0],sum(bool(a) for a in d.values()))
