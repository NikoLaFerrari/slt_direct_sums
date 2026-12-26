"""Refined strict fiber inequality with local two-input cycle-rank witnesses."""
from collections import defaultdict
from itertools import product, combinations
from pure_support import cycles
from rank_budget import subspaces
from search_ds import less_than


def binary_sum(form,weighted,constant,zero,one):
    buckets=defaultdict(list)
    for var,weight in weighted:
        buckets[weight.bit_length()-1].append(var)
    for i in range(constant.bit_length()):
        if constant>>i&1:buckets[i].append(one)
    digits=[]
    i=0
    while i<=max(buckets,default=-1):
        col=buckets[i]
        while len(col)>=2:
            a,b=col.pop(),col.pop()
            c=col.pop() if col else zero
            bit,carry=form.var(),form.var()
            for u,v,w in product((False,True),repeat=3):
                form.add(-a if u else a,-b if v else b,-c if w else c,
                         bit if u^v^w else -bit)
            for x,y in ((a,b),(a,c),(b,c)):
                form.add(-x,-y,carry)
                form.add(x,y,-carry)
            if col:col.append(bit)
            else:digits.append(bit)
            buckets[i+1].append(carry)
            if not col:break
        else:
            digits.append(col.pop() if col else zero)
        i+=1
    return digits


def add_density(form,kinds,member):
    shape=(3,3,*(3 if t=="T" else 2 for t in kinds))
    rows={(x,y,*w): m[3*x+y] for w,m in member.items() for x,y in product(range(3),repeat=2)}
    inactive=[]
    for w,v in rows.items():
        for i,k in enumerate(kinds,2):
            if k=="T" and w[i]!=2:continue
            u=form.var()
            inactive.append((u,1))
            form.add(-u,v)
            for b in range(shape[i]):
                if b!=w[i]:form.add(-u,-rows[w[:i]+(b,)+w[i+1:]])
    costs=[]
    for i,n in enumerate(shape):
        if n!=3:continue
        for w in rows:
            if w[i]!=0:continue
            flag=form.var()
            costs.append((flag,1))
            form.add(*(-rows[w[:i]+(b,)+w[i+1:]] for b in range(n)),flag)
    for i,j in combinations(range(6),2):
        a,b=shape[i],shape[j]
        layers=defaultdict(dict)
        for w,v in rows.items():
            ctx=tuple(x for t,x in enumerate(w) if t!=i and t!=j)
            layers[ctx][w[i],w[j]]=v
        realized={}
        for cycle in cycles((a,b)):
            mask=sum(1<<(x*b+y) for x,y in cycle)
            flag=form.var()
            realized[mask]=flag
            for line in layers.values():form.add(*(-line[e] for e in cycle),flag)
        spaces=subspaces(tuple(realized))
        for dim in range(1,(a-1)*(b-1)+1):
            outside=[]
            for space in spaces:
                if len(space)!=1<<(dim-1):continue
                flag=form.var()
                outside.append(flag)
                for z,v in realized.items():
                    if z not in space:form.add(-v,flag)
            contributes=form.var()
            form.add(*(-v for v in outside),contributes)
            costs.append((contributes,2))
    one,zero=form.var(),form.var()
    form.add(one);form.add(-zero)
    r1=1+sum(n-1 for n in shape)
    lhs=binary_sum(form,costs,2*(1+2*r1),zero,one)
    rhs=binary_sum(form,inactive,1,zero,one)
    width=max(len(lhs),len(rhs))
    literal=less_than(form,lhs+[zero]*(width-len(lhs)),rhs+[zero]*(width-len(rhs)))
    form.add(literal)
