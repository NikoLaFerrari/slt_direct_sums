"""Directed parity checks for additional four-input marginal projections."""
from functools import lru_cache
from itertools import product,combinations,permutations
from collections import defaultdict
from pure_support import cycles,LINES

@lru_cache(None)
def ternary_prisms(shape):
    # Minimal nonzero even subsets in a ternary subbox of three positions.
    words=list(product(*(range(n) for n in shape)))
    all_modes=[]
    for c in product(*(range(n-1) for n in shape)):
        all_modes.append(sum(1<<i for i,w in enumerate(words)
                             if all(w[j] in (c[j],shape[j]-1) for j in range(3))))
    space=[0]
    for base in all_modes:space += [x^base for x in space]
    kept=[]
    for mask in sorted(space[1:],key=int.bit_count):
        if not any(z&mask==z for z in kept):
            kept.append(mask)
    return [tuple(words[i] for i in range(len(words)) if (mask>>i)&1) for mask in kept]


def more_constraints(form,kinds,support,groups,member,rounds=0,limit=0):
    from itertools import combinations as choose
    q=dict(T=3,Q=4,B=2)
    all_sizes=(3,3,*(q[k] for k in kinds))
    rows=[((e//3,e%3,*w),vars[g]) for w,vars in member.items()
          for g,group in enumerate(groups) for e in group]
    for J in choose(range(6),4):
        sizes=tuple(all_sizes[i] for i in J)
        generators=defaultdict(set)
        for w,var in rows:
            generators[tuple(w[i] for i in J)].add(var)
        lookup={}
        for t,vars in generators.items():
            if len(vars)==1: lookup[t]=next(iter(vars))
            else:
                v=form.var();lookup[t]=v
                for u in sorted(vars):form.add(-u,v)
        if rounds:
            from peel_rounds import add_peeling
            for t, sources in generators.items():
                if len(sources) > 1:
                    form.add(-lookup[t],*sorted(sources))
            add_peeling(form,lookup,rounds)
        if limit:
            from ternary4 import add_circuits
            add_circuits(form,sizes,lookup,limit)
        seen=set()
        def add(pattern,full):
            lits=[]
            for w in full:
                v=lookup.get(w)
                if v is None:return
                lits.append(v)
            key=tuple(sorted(set(lits)))
            if key not in seen:
                seen.add(key);form.add(*(-v for v in key))
        idx=range(4)
        for pair in [(0,1),(0,2),(0,3)]:
            if J[:2]==(0,1) and pair==(0,1):continue
            rest=tuple(i for i in idx if i not in pair)
            order=(pair+rest)
            reverse=tuple(order.index(i) for i in idx)
            for x in cycles([sizes[i] for i in pair]):
                for y in cycles([sizes[i] for i in rest]):
                    add(None,(tuple(z[i] for i in reverse)
                              for a,b in product(x,y) for z in [a+b]))
        for i in idx:
            rest=tuple(j for j in idx if i!=j)
            # If one position is binary every 4D box is already a prism on
            # that position, and this pass adds its complete ternary section.
            if min(sizes)==2 and sizes[i]!=2:continue
            small=tuple(min(sizes[j],3) for j in rest)
            for sub in product(*(choose(range(sizes[j]),d) for j,d in zip(rest,small))):
                for pseudo in ternary_prisms(small):
                    lifted=[tuple(sub[k][w[k]] for k in range(3)) for w in pseudo]
                    for x in choose(range(sizes[i]),2):
                        add(None,(w[:i]+(a,)+w[i:] for w in lifted for a in x))
