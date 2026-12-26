from ubits import *
from ast import literal_eval
import functools
def readlog(fname):
 for ln in open(fname):
    if 'SAT ' in ln:
        w=ln[ln.index('SAT '):].split(' ',2)
        try:
            yield w[1],{key:sum(1<<a for a in d) for key,d in literal_eval(w[2]).items()}
        except (SyntaxError,ValueError):pass
def tt(v,n=5):
 return sum(1<<j for j,t in enumerate(combinations(range(n),3)) if len({x&sum(1<<i for i in t) for x in bits(v)})==8)
def onion(v):return functools.reduce(int.__or__,v,0)
def score(S):
 X=onion(S.values())
 p={h:profile(k) for h,k in S.items()}
 proj={}
 for j in [0,1]:
    us={a:onion(k for h,k in S.items() if h[j]==a) for a in set(h[j] for h in S)}
    proj[j]=[sum(profile(k).bit_count() for k in us.values()),sum(tt(k).bit_count() for k in us.values())]
 return X.bit_count(),tt(X).bit_count(),sum(k.bit_count() for k in p.values()),3*onion(p.values()).bit_count(),proj
if __name__=='__main__':
 for f in __import__('sys').argv[1:]:
    for k,S in readlog(f):print(k,score(S))
