"""Cardinality consequences of parity independence on two pure ternary axes."""
from functools import lru_cache, reduce
from operator import or_


@lru_cache(None)
def subspaces(vectors):
    spaces={frozenset({0})}
    for v in vectors:
        spaces.update(frozenset(s|{u^v for u in s}) for s in list(spaces))
    return sorted(spaces,key=lambda s:(len(s),sorted(s)))


def bound(form,values,cap):
    """Truncated unary totalizer. A true input forces every justified threshold."""
    if len(values)<=cap:
        return
    def merge(xs):
        if len(xs)==1:return xs
        n=len(xs)//2
        a,b=merge(xs[:n]),merge(xs[n:])
        out=[form.var() for _ in range(min(len(a)+len(b),cap+1))]
        for i,v in enumerate(a):form.add(-v,out[i])
        for j,w in enumerate(b):form.add(-w,out[j])
        for i,v in enumerate(a):
            for j,w in enumerate(b[:len(out)-i-1]):
                form.add(-v,-w,out[i+j+1])
        return out
    form.add(-merge(values)[cap])


def add_budget(form,groups,cells,vectors,multiplier,global_only=False):
    spaces=subspaces(tuple(vectors))
    cols={e:g for g,group in enumerate(groups) for e in group}
    cell_list=list(cells.values())
    cache={}
    for space in spaces:
        d=len(space).bit_length()-1
        if d<2 or (global_only and space!=spaces[-1]):continue
        charges=[]
        for t in range(1,d+1):
            patterns=set()
            for s in spaces:
                if len(s)==2**t and s<=space:
                    mask=reduce(or_,s)
                    patterns.add(frozenset(g for e,g in cols.items() if mask>>e&1))
            signature=tuple(sorted(tuple(sorted(p)) for p in patterns
                                   if not any(other<p for other in patterns)))
            if signature not in cache:
                flags=[]
                for cell in cell_list:
                    if len(signature)==1 and len(signature[0])==1:
                        flags.append(cell[signature[0][0]])
                        continue
                    v=form.var()
                    for pattern in signature:
                        form.add(*(-cell[g] for g in pattern),v)
                    flags.append(v)
                cache[signature]=flags
            charges.extend(cache[signature])
        bound(form,charges,d*multiplier)
