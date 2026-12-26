from collections import Counter
import itertools
from shuffle import kernel,proj
def read_seed(name):
    with open(name) as f:
        for i in range(2):
            n,k,N=map(int,next(f).split())
            yield {tuple(map(int,next(f).split())) for _ in range(N)}
def lines(R,i):
    a={}
    for r in R:a.setdefault(r[:i]+r[i+1:],set()).add(r[i])
    return a
def passes(A,s=5,m=2):
    return len(A)>=s and all(len(set(row))>=m for row in zip(*A))
def core(R,test=passes):
    R=set(R)
    while R:
        old=len(R)
        for i in range(len(next(iter(R)))):
            p={key for key,v in lines(R,i).items() if test(v)}
            R={r for r in R if r[:i]+r[i+1:] in p}
        if old==len(R):return R
    return R
def joint(F,G):
    return {tuple(zip(a,b)) for a in F for b in G}
if __name__=="__main__":
    import sys
    for name in sys.argv[1:]:
        F,G=read_seed(name)
        R=core(joint(F,G))
        print(name,len(F),len(G),len(R),len(core(joint(F,G),lambda c:passes(c,m=1))))
        print(len({tuple(x for x,y in a) for a in R}))
        for i in range(3):print(Counter(tuple(len(set(x)) for x in zip(*v)) for v in lines(R,i).values()))
