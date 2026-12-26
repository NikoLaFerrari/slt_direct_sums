"""Restrictions for an injective four-symbol input following two pure ternary inputs."""
from itertools import permutations, product, combinations
from functools import reduce
from operator import or_
from rank_budget import bound

CANONICAL = (238,245,350,371)


def exceptional_patterns():
    patterns=set()
    for a,b in product(permutations(range(3)),repeat=2):
        for transpose in (False,True):
            perm=[3*b[y]+a[x] if transpose else 3*a[x]+b[y] for x,y in product(range(3),repeat=2)]
            parts=[sum(1<<perm[j] for j in range(9) if m>>j&1) for m in CANONICAL]
            patterns.update(permutations(parts))
    assert len(patterns)==216
    return sorted(patterns)


def add_quaternary(form,kinds,member,groups,mode):
    if kinds[-1]!="Q":raise ValueError("the last residual input must be Q")
    if len(groups)!=9:raise ValueError("the pure support must have all nine edges")
    left=kinds[:-1]
    shapes={"T":3,"B":2}
    shape=tuple(shapes[k] for k in left)
    hs=list(product(*(range(n) for n in shape)))
    occupied={}
    forced={}
    for h in hs:
        occ=form.var()
        occupied[h]=occ
        words=[u for v in range(4) for u in member[h+(v,)]]
        for u in words:form.add(-u,occ)
        form.add(-occ,*words)
        if left!="TTT":form.add(occ)
    for h in hs:
        for i,k in enumerate(left):
            if k=="T" and h[i]<2:
                for a in range(3):form.add(-occupied[h],occupied[h[:i]+(a,)+h[i+1:]])
    patterns=exceptional_patterns()
    canonical=[]
    ordinary=[]
    for h in hs:
        bad=form.var()
        forced[h]=bad
        good=form.var()
        ordinary.append(good)
        form.add(-occupied[h],bad,good)
        indicators=[]
        for parts in patterns:
            flag=form.var()
            indicators.append(flag)
            contains=[]
            for q,m in enumerate(parts):
                for e,v in enumerate(member[h+(q,)]) :
                    form.add(-flag,v if m>>e&1 else -v)
                    contains.append(v if m>>e&1 else -v)
            if mode=="ordinary":form.add(*(-v for v in contains))
            if parts==CANONICAL:canonical.append(flag)
        form.add(-bad,*indicators)
    bound(form,ordinary,12)
    if mode=="ordinary":
        for bad in forced.values():form.add(-bad)
    elif mode=="exceptional":
        form.add(*canonical)
    else:raise ValueError(mode)
    # A full slice cannot be contained in the projected slice at another
    # value of a residual position. It would extend along that position.
    for j,n in enumerate(shape):
        projected={}
        for value in range(n):
            for q,e in product(range(4),range(9)):
                v=form.var()
                projected[value,q,e]=v
                choices=[member[h+(q,)][e] for h in hs if h[j]==value]
                for x in choices:form.add(-x,v)
                form.add(-v,*choices)
        for h in hs:
            for a in range(n):
                if a==h[j]:continue
                private=[]
                for q,e in product(range(4),range(9)):
                    v=form.var();private.append(v)
                    form.add(-v,member[h+(q,)][e])
                    form.add(-v,-projected[a,q,e])
                form.add(-occupied[h],*private)
