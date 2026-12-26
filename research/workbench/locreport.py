from satinspect import *
import sys
def loadloc(f,bc=(3,3)):
 for l in open(f):
    a,b,c,d,e,g,*ws=l.split()
    if c!='10':continue
    k=int(b);s={h:int(w) for h,w in zip(product(*(range(n) for n in bc)),ws)}
    yield k,s
def report(f,bc=(3,3)):
 ok=defaultdict(list)
 lines={}
 for l in open(f):
    a,b,c,d,e,g,*ws=l.split()
    lines[int(b)]=int(c)
 for k,s in loadloc(f,bc):
    n,t,w,z,D=score(s)
    db,dc=D[0][0],D[1][0]
    ok[t].append((k,w,db,dc,db+dc,w+db+dc,db+dc-4*profile(k).bit_count(),sum(bool(p) for p in s.values())))
 print(f,Counter((tt(q).bit_count(),s) for q,s in lines.items()))
 for t,dd in ok.items():
    print(t,len(dd), [min(w) for w in zip(*dd)])
if __name__=='__main__':
 for f in sys.argv[1:]: report(f)
