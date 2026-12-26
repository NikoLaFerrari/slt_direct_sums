"""Small marginal obstruction tests, restricted to six input traces."""
from itertools import product,combinations,permutations
from collections import defaultdict, Counter
from search_ds import Formula,forbid_pseudocube,projection
from rank_budget import bound
from pure_support import cycles
from strengthen import ternary_prisms
from functools import lru_cache

def encode(shape,path,anchor,full_rank=True,project_three=True,caps=1,force=True,extreme=1,trace_cost=False,p=0):
    # Q = always active quaternary, P = always active ternary
    sizes=tuple(dict(P=3,Q=4,T=3,B=2)[k] for k in shape)
    axes=tuple(range(len(shape)))
    assert len(axes)==6 and shape.startswith('TTTT')
    f=Formula()
    def box(keep):return product(*(range(sizes[i]) for i in keep))
    def near(u,j,n):return [u[:j]+(a,)+u[j+1:] for a in range(n) if a!=u[j]]
    def mandatory(i,a):return shape[i] in 'PQ' or (shape[i]=='T' and a<2)
    rows={w:f.var() for w in box(axes)}
    observed={axes:rows}
    def obs(keep):
        if keep in observed:return observed[keep]
        cells=defaultdict(list)
        for w,v in rows.items():cells[projection(w,keep)].append(v)
        seen={u:f.var() for u in cells}
        for u,items in cells.items():
            for x in items:f.add(-x,seen[u])
            f.add(-seen[u],*items)
        observed[keep]=seen
        return seen
    def add_moves(keep,seen):
        for u,v in seen.items():
            alts=[[seen[k] for k in near(u,j,sizes[i])] for j,i in enumerate(keep)]
            for j,i in enumerate(keep):
                if mandatory(i,u[j]):f.add(-v,*alts[j])
            for j,k in combinations(range(len(keep)),2):
                f.add(-v,*alts[j],*alts[k])
    for i,n in enumerate(sizes):
        for x in range(n):f.add(*(v for w,v in rows.items() if w[i]==x))
    add_moves(axes,rows)
    if project_three:
        for keep in combinations(axes,3):
            seen=obs(keep)
            add_moves(keep,seen)
            for u,v in seen.items():
                neighbors=[[seen[k] for k in near(u,j,sizes[i])] for j,i in enumerate(keep)]
                for j,i in enumerate(keep):
                    if mandatory(i,u[j]):continue
                    for k in range(3):
                        if k==j:continue
                        for z in range(len(neighbors[k])):
                            f.add(-v,*neighbors[j],*neighbors[k][:z],*neighbors[k][z+1:])
    # Optional 5-projection one-bit deficient. The bit is common, hence the
    # union of every deficient context has rank at most two.
    if trace_cost:
        for i,k in enumerate(shape):
            if k!='B':continue
            rest=tuple(j for j in axes if i!=j)
            dup={}
            for u in box(rest):
                a=f.var();dup[u]=a
                f.add(*(-rows[u[:i]+(b,)+u[i:]] for b in range(2)),a)
            bound(f,list(dup.values()),1+sum(sizes[j]-1 for j in rest)+sum((sizes[j]-1)*(sizes[k]-1) for j,k in combinations(rest,2)))
            for triple in combinations(rest,3):
                pts={u:f.var() for u in box(triple)}
                ids=[rest.index(i) for i in triple]
                for u,v in dup.items():f.add(-v,pts[projection(u,ids)])
                for pattern in ternary_prisms(tuple(sizes[j] for j in triple)):
                    f.add(*(-pts[u] for u in pattern))
    for i,k in enumerate(shape):
        if k not in "PQ":continue
        rest=tuple(j for j in axes if i!=j)
        merged=obs(rest)
        cost=[]
        for u,v in merged.items():
            vals=[rows[u[:i]+(a,)+u[i:]] for a in range(sizes[i])]
            cost.append(v)
            for z in range(3,sizes[i]+1):
                q=f.var();cost.append(q)
                for cs in combinations(vals,z):f.add(*(-t for t in cs),q)
        cap=1+sum(sizes[j]-1 for j in rest)+sum((sizes[j]-1)*(sizes[k]-1) for j,k in combinations(rest,2))
        bound(f,cost,(sizes[i]-1)*cap)
        for x,y in combinations(range(sizes[i]),2):
            dup={}
            for u in box(rest):
                a=f.var();dup[u]=a
                f.add(-rows[u[:i]+(x,)+u[i:]],-rows[u[:i]+(y,)+u[i:]],a)
            bound(f,list(dup.values()),cap)
    # Match the cycles on the complementary pure/bit or pure/T pair.
    # With a ternary pure direction and a bit, one may normalize the
    # nonempty occupied pure levels to contain 0 and 1 throughout.
    for keep in combinations(axes,4):
        seen=obs(keep); add_moves(keep,seen)
        drop=tuple(i for i in axes if i not in keep)
        # Exact projection peeling
        if full_rank:
            if all(sizes[j]!=2 for j in keep):
                forbid_pseudocube(f,seen,False)
            for a,i in enumerate(keep):
                if sizes[i]!=2 and 2 in tuple(sizes[k] for k in keep):continue
                rest=keep[:a]+keep[a+1:]
                for x,y in combinations(range(sizes[i]),2):
                    common={u:f.var() for u in box(rest)}
                    for u,z in common.items():
                        f.add(-seen[u[:a]+(x,)+u[a:]],-seen[u[:a]+(y,)+u[a:]],z)
                    for pat in ternary_prisms(tuple(sizes[k] for k in rest)):
                        f.add(*(-common[u] for u in pat))
        deficient={}
        reason=[]
        for u,v in seen.items():
            d=f.var(); deficient[u]=d
            f.add(-d,v)
            admit=[]
            for j,i in enumerate(keep):
                if mandatory(i,u[j]):continue
                alts=[seen[t] for t in near(u,j,sizes[i])]
                r=f.var();admit.append(r)
                f.add(-v,*alts,r)
                f.add(-r,d)
                for x in alts:f.add(-r,-x)
                if all(shape[z]=='T' for z in keep):
                    m=sum(c<2 for c in u)
                    if (m-anchor)*extreme>0:f.add(-r)
            f.add(-d,*admit)
            reason.append(d)
            # Every word over a deficient cell must move in all directions
            # of the other pair.
            for x in box(drop):
                w=tuple(u[keep.index(i)] if i in keep else x[drop.index(i)] for i in axes)
                for i in drop:
                    f.add(-d,-rows[w],*(rows[u2] for u2 in near(w,i,sizes[i])))
        f.add(*reason)
        if keep==axes[:4]:
            u=(2,)+(0,)*anchor+(2,)*(3-anchor)
            f.add(seen[u]);f.add(-seen[(0,)+u[1:]]);f.add(-seen[(1,)+u[1:]])
            # Normalize one edge in the complementary pseudocube.
            if shape[4:]=='BB':f.add(rows[u+(0,0)])
            elif shape[4:]=='TB':f.add(rows[u+(0,0)])
            elif shape[4:]=='TT':f.add(rows[u+(0,0)])
            elif shape[4:]=='PB':
                for p in (0,1):
                    for z in (0,1):f.add(rows[u+(p,z)])
            elif shape[4:]=='TP':
                f.add(rows[u+(0,0)])
                f.add(rows[u+(0,1)])
        if caps:
            cap=(sizes[drop[0]]-1)*(sizes[drop[1]]-1)
            mandatory_flags={}
            for u,d in deficient.items():
                t=f.var();mandatory_flags[u]=t;f.add(-d,t)
                f.add(-t,seen[u])
            for u,t in mandatory_flags.items():
                for j,i in enumerate(keep):
                    alts=near(u,j,sizes[i])
                    for k in alts:
                        must=[] if mandatory(i,u[j]) else [-deficient[u]]
                        f.add(-t,*must,-seen[k],*(seen[v] for v in alts if v!=k),mandatory_flags[k])
            bound(f,list(mandatory_flags.values()),cap*(1+sum(sizes[i]-1 for i in keep)))
            if cap==1:
                for a,b in combinations(range(4),2):
                    cells={u:f.var() for u in box((keep[a],keep[b]))}
                    for w,v in mandatory_flags.items():f.add(-v,cells[w[a],w[b]])
                    for c in cycles((sizes[keep[a]],sizes[keep[b]])):f.add(*(-cells[k] for k in c))
            elif caps>1:
                for i in keep:
                    if sizes[i]!=2:continue
                    a=keep.index(i);sec=[]
                    for u in box(keep[:a]+keep[a+1:]):
                        t=f.var();sec.append(t)
                        f.add(-seen[u[:a]+(1,)+u[a:]],-deficient[u[:a]+(0,)+u[a:]],t)
                        f.add(-seen[u[:a]+(0,)+u[a:]],-deficient[u[:a]+(1,)+u[a:]],t)
                    bound(f,sec,cap)
        if force:
            # From a given deficient u there must be a deletion avoiding
            # at least one pair in every cycle, otherwise its whole
            # complementary pseudocube is projected onto that cycle.
            for a,b in combinations(range(4),2):
                survivor={}
                for x in box((keep[a],keep[b])):
                    lookup={w:f.var() for w in seen if (w[a],w[b])!=x}
                    for w,z in lookup.items():f.add(-z,seen[w])
                    for w,z in lookup.items():
                        alts=[[lookup[k] for k in near(w,j,sizes[i]) if k in lookup] for j,i in enumerate(keep)]
                        for j,i in enumerate(keep):
                            if mandatory(i,w[j]):f.add(-z,*alts[j])
                        for j,k in combinations(range(4),2):f.add(-z,*alts[j],*alts[k])
                    survivor[x]=lookup
                for c in cycles((sizes[keep[a]],sizes[keep[b]])):
                    for u,d in deficient.items():
                        f.add(-d,*(survivor[x][u] for x in c if u in survivor[x]))
    f.write(path)
    return f.variables,f.clauses

