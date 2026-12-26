from collections import deque
from itertools import permutations, product, combinations

def choices(arcs):
    opts = [None] + [(t,) for t in sorted(set(i for i, j in arcs))] + list(arcs)
    out={}
    for s in opts:
        if s is None:
            out[s] = {t: [(t,)] for t,j in arcs}
        elif len(s)==1:
            t,=s
            out[s] = {t: [None]}
            out[s].update({j:[(t,j)] for i,j in arcs if i==t})
        else:
            t,j=s
            out[s]={t:[s], j:[(t,)]}
    return out

def game(n,arcs,disjoint=False,show=False):
    a=[choices(t) for t in arcs]
    remain=set()
    for x in product(*a):
        union=set()
        if disjoint:
            u=[i for state in x if state for i in state]
            if len(u)>len(set(u)): continue
        remain.add(x)
    while True:
        bad=set()
        for x in remain:
            for i in range(n):
                edits=[(w,*opt[w].get(i,())) for opt,w in zip(a,x)]
                if any(sum(w==z for w,z in zip(x,y))<len(x) and y in remain for y in product(*edits)):continue
                if any(w is not None and len(w)>1 and w[0]==i for w in x):continue
                bad.add(x)
                break
        if not bad:break
        remain.difference_update(bad)
    if show:
        for x in sorted(repr(x) for x in remain):print(x)
    return len(remain)
def path(n):return tuple((i,i+1) for i in range(n-1))
def cycle(n):return path(n)+((n-1,0),)
def star(n):return tuple((i,n-1) for i in range(n-1))

def move(a,p):return tuple((p[i],p[j]) for i,j in a)
def first(n,r,base,disjoint=False):
    a=sorted({tuple(sorted(move(base,p))) for p in permutations(range(n))})
    from itertools import combinations_with_replacement
    for b in combinations_with_replacement(a,r-1):
        arcs=(base,)+b
        z=game(n,arcs,disjoint)
        if z:
            print(base, 'r',r,'disjoint',disjoint, b, z)
            return b
    print(base,'r',r,'disjoint',disjoint,'no')
if __name__=='__main__':
    for disjoint in [True,False]:
        for d in [star(3),cycle(3),path(3),((0,1),(0,2))]:
            first(3,2,d,disjoint)
        first(4,3,path(4),disjoint)
