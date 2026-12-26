"""Enumerate triples of alphabets of size at least four under a 24-cell cutoff."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement
from math import prod

def cells(h):
    while h:
        x=h&-h
        yield x.bit_length()-1
        h^=x

def peel(points):
    remaining=set(points)
    while remaining:
        dead=set()
        for i in range(len(points[0])):
            counts=Counter(p[:i]+p[i+1:] for p in remaining)
            dead.update(p for p in remaining if counts[p[:i]+p[i+1:]]==1)
        if not dead:return True
        remaining-=dead
    return False

def parts(points):
    lines=defaultdict(list)
    for k,w in enumerate(points):
        for j in range(len(w)):
            lines[j,w[:j]+w[j+1:]].append(k)
    group=list(range(len(points)))
    for c in lines.values():
        assert len(c)>=2
        if len(c)==2:
            x,y=[group[i] for i in c]
            if x!=y:group=[x if j==y else j for j in group]
    packs=sorted(([points[j] for j,t in enumerate(group) if t==g] for g in set(group)),key=len)
    index={p:i for i,u in enumerate(packs) for p in u}
    long={tuple(sorted(index[points[i]] for i in c)) for c in lines.values() if len(c)>2}
    return packs,long

def pair_ok(points):
    if len(points)>11:return False
    return all(not peel(block) for block in parts(points)[0])

def shape(n,m,r):
    assert 4<=n<=m<=r<=5
    lines=[((1<<m)-1)<<i*m for i in range(n)]
    lines.extend(sum(1<<(j+m*i) for i in range(n)) for j in range(m))
    def graph(g):return all((g&z).bit_count()!=1 for z in lines)
    def full(g):return all((g&z).bit_count()>=2 for z in lines)
    # Normalize a layer that is a rectangle. At least one layer has
    # size four since at most 23 cells are allowed.
    first=(1<<0)|(1<<1)|(1<<m)|(1<<(m+1))
    rect=[sum(1<<(i*m+j) for i,j in product(a,b)) for a in combinations(range(n),2) for b in combinations(range(m),2)]
    def size(k):return [g for subset in combinations(range(n*m),k) if graph(g:=sum(1<<i for i in subset))]
    forms={4:rect}
    if r==4:
        assert n==m==4
        forms[6]=size(6);forms[7]=size(7)
    @lru_cache(None)
    def decode(h):return tuple(divmod(i,m) for i in cells(h))
    @lru_cache(None)
    def pass01(h):return pair_ok(decode(h))
    for ks in combinations_with_replacement(sorted(forms),r-2):
        if 4+sum(ks)+ks[-1]>23:continue
        for others in product(*(forms[k] for k in ks)):
            if any(x.bit_count()==y.bit_count() and x>y for x,y in zip(others,others[1:])):continue
            u=first;twice=0
            for g in others:twice|=g&u;u|=g
            if u.bit_count()>11 or not full(u) or not pass01(u):continue
            # The last layer must cover every pair used only once.
            # It can use no pair outside the union of earlier layers.
            need=u^twice;maxsize=23-4-sum(ks)
            if need.bit_count()>maxsize:continue
            optional=twice
            while True:
                z=need|optional
                if ks[-1]<=z.bit_count()<=maxsize and graph(z):
                    ls=(first,*others,z)
                    T=tuple((*w,k) for k,h in enumerate(ls) for w in decode(h))
                    if all(pair_ok(tuple({(w[j],w[2]) for w in T})) for j in range(2)):yield T
                if not optional:break
                optional=(optional-1)&twice

def check(T):
    p,edges=parts(T)
    if any(peel(c) for c in p):return 'cube'
    # Any component with at least twice the remaining allowance has
    # to carry a binary box. Otherwise it costs 50% extra or more.
    boxes={i for i,c in enumerate(p) if len(c)>=2*(24-len(T))}
    odd={frozenset(i for i,t in Counter(c).items() if t%2) for c in edges}
    triples={frozenset(c) for c in edges if len(c)==3 and len(set(c))==3}
    if len(p)==3 and triples and len(boxes)>=2:
        assert odd<={frozenset(),frozenset(range(3))}
        return 'three'
    if len(p)==5 and len(triples)==2:
        A,B=triples
        assert len(A&B)==1 and (A&B)<=boxes and len(A&boxes)>=2 and len(B&boxes)>=2
        assert odd<={frozenset(),A,B,A^B}
        return 'five'
    # Three 7-cell cubes around a shared missing corner.
    assert sorted(map(len,p))==[1,7,7,7] and set(range(1,4))<=boxes
    origin=p[0][0]
    for far in p[1:]:
        block=set(far+[origin])
        assert all(len({w[k] for w in block})==2 for k in range(3))
    assert all(len({t[k] for t in T})==4 for k in range(3))
    return 'three corners'
if __name__=='__main__':
    for s in combinations_with_replacement((4,5),3):
        data=Counter(check(t) for t in shape(*s))
        print(s,sum(data.values()),data,flush=True)
