"""Exact marginal rank checks and fiber bounds for the TTTB and TTTT cases."""
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict
from search_ds import forbid_pseudocube
from rank_budget import bound

@lru_cache(None)
def fiber_modes(q,r):
    vectors=[0]
    for a,b in product(range(q-1),range(r-1)):
        mask=sum(1<<(i*r+j) for i in (a,q-1) for j in (b,r-1))
        vectors += [v^mask for v in vectors]
    return [[mask for index,mask in enumerate(vectors) if index.bit_length()==p]
            for p in range(1,(q-1)*(r-1)+1)]


def add_exact_ternary(form,kinds,member,budget=True,anchor_case=None):
    shape=(3,3,*(3 if t=="T" else 2 for t in kinds))
    rows={ (x,y,*w): m[3*x+y] for w,m in member.items() for x,y in product(range(3),repeat=2)}
    for J in combinations(range(6),4):
        if any(shape[i]!=3 for i in J):continue
        rest=tuple(i for i in range(6) if i not in J)
        q,r=(shape[i] for i in rest)
        groups=defaultdict(dict)
        for w,var in rows.items():
            groups[tuple(w[i] for i in J)][tuple(w[i] for i in rest)]=var
        present={}
        for u,layer in groups.items():
            v=form.var()
            present[u]=v
            for n in layer.values():form.add(-n,v)
            form.add(-v,*layer.values())
        if J==(0,1,2,3):
            anchors=[]
            for b in (0,2):
                anchor=form.var()
                anchors.append(anchor)
                # The two complementary directions are active everywhere in
                # this fiber. Normalize a private label on each omitted T.
                form.add(-anchor,groups[0,0,2,b][0,0])
                for a in (0,1):form.add(-anchor,-present[0,0,a,b])
            form.add(*anchors)
        if J==(0,1,2,3) and anchor_case is not None:
            if kinds!="TTTB":raise ValueError("the six anchor cases are for TTTB")
            b,choice=divmod(anchor_case,3)
            b=(0,2)[b]
            vals=[(0,1),(0,2),(0,1,2)][choice]
            for a in (0,1):form.add(-present[0,0,a,b])
            for t,bit in product(range(3),range(2)):
                v=groups[0,0,2,b][t,bit]
                form.add(v if t in vals else -v)
            form.add(rows[1,0,2,b,0,0])
            form.add(rows[0,1,2,b,0,0])
            if b==2:form.add(rows[0,0,2,0,0,0])
        if budget:
            charges=[]
            modes=fiber_modes(q,r)
            for family in modes:
                for u,layer in groups.items():
                    flag=form.var()
                    charges.append(flag)
                    for mask in family:
                        form.add(*(-layer[divmod(i,r)] for i in range(q*r) if mask>>i&1),flag)
            bound(form,charges,(q-1)*(r-1)*9)
        forbid_pseudocube(form,present,False)
