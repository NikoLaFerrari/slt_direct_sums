from smallpair import *
from aalast import maps,image
import sys
from functools import lru_cache
@lru_cache(None)
def moves():return list(maps())
@lru_cache(None)
def induced(m):
 return [tuple(GROUPS[2].index(tuple(sorted(((f[1<<i]^f[0]).bit_length()-1,(f[1<<j]^f[0]).bit_length()-1)))) for i,j in GROUPS[2]) for f in moves() if image(m,f)==m]
def testlist():
 for l in open('ttAA.log'):
    n,r,*_=l.split()
    if r=='20':continue
    m=int(n.split('-')[-1]);
    for i in bits(profile(m)):
        if min(x[i] for x in induced(m))==i:yield m,i
def findstars(*fl):
 d=defaultdict(set)
 for f in fl:
    for l in open(f):
        n,m,js,a,*rest=l.split()
        if n=='AA' and len(js)<6 and a=='3' and rest[0]=='20':
            c=int(m);i=int(js[1]);d[c].update(x[i] for x in induced(c))
 return d
if __name__=='__main__':
   args=[]
   done=set()
   for f in sys.argv[3:]:
        for l in open(f):
            n,m,js,a,*rest=l.split()
            if n=='AA' and len(js)<6 and a=='3' and rest[0] in ('10','20'):done.add((int(m),int(js[1])))
   for m,i in testlist():
        if (m,i) not in done:args.append(('AA',m,(i,),3,int(sys.argv[2])))
   print('queued',len(args),file=sys.stderr)
   with get_context('fork').Pool(int(sys.argv[1])) as pool:
        for x in pool.imap_unordered(test,args):print(*x,flush=True)
