"""Enforce dimension bounds on three-input even subspaces by counting possible pivots."""
from functools import lru_cache
from itertools import product
from rank_budget import bound

@lru_cache(None)
def modes(size):
    words=list(product(range(3),range(3),range(size)))
    pivots=list(product(range(2),range(2),range(size-1)))
    space=[0]
    for corner in pivots:
        z=sum(1<<j for j,w in enumerate(words) if all(x in (c,end) for x,c,end in zip(w,corner,(2,2,size-1))))
        space.extend([a^z for a in space])
    return [[tuple((w[2],3*w[0]+w[1]) for j,w in enumerate(words) if z>>j&1)
             for i,z in enumerate(space) if i.bit_length()==p] for p in range(1,len(pivots)+1)]


def add_slice_budgets(form,kinds,member):
    shape=tuple(dict(T=3,B=2)[k] for k in kinds)
    for i,qi in enumerate(shape):
        pivots=modes(qi)
        flags=[[] for _ in pivots]
        for ctx in product(*(range(n) for n in shape[:i]+shape[i+1:])):
            line=[member[ctx[:i]+(v,)+ctx[i:]] for v in range(qi)]
            for j,certs in enumerate(pivots):
                flag=form.var()
                flags[j].append(flag)
                for certificate in certs:
                    form.add(*(-line[v][e] for v,e in certificate),flag)
        prefix=[]
        for j,group in enumerate(flags,1):
            prefix+=group
            bound(form,prefix,j)
