"""One bit slice in a 6-input trace: min4 and boundary contained in rank 2."""
from search_ds import Formula,forbid_pseudocube,projection,core
from strengthen import ternary_prisms
from pure_support import cycles
from rank_budget import bound
from itertools import product,combinations
from collections import defaultdict,Counter
from sat_jobs import run
from pathlib import Path
import json
def encode(path,t=5,m=None,hi=False,n=5,anchor='missing',enhance=False,all_labels=False,sym=True,force=True):
    assert n==5
    axes=tuple(range(n));sizes=tuple([3]*t+[2]*(n-t))
    def box(keep):return product(*(range(sizes[i]) for i in keep))
    f=Formula()
    member={w:f.var() for w in box(axes)}
    border={w:f.var() for w in box(axes)}
    perms=range(3)
    f.add(*member.values())
    if all_labels:
        for i,k in enumerate(sizes):
            for a in range(k):f.add(*(v for w,v in member.items() if w[i]==a))
    def project(source,keep):
        var={u:f.var() for u in box(keep)}
        cells=defaultdict(list)
        for w,v in source.items():cells[projection(w,keep)].append(v)
        for u,w in var.items():
            f.add(-w,*cells[u])
            for v in cells[u]:f.add(-v,w)
        return var
    def neighbors(s,j,q):return [s[:j]+(a,)+s[j+1:] for a in range(q) if a!=s[j]]
    bproj={}
    for keep in combinations(axes,3):
        lookup=project(border,keep)
        bproj[keep]=lookup
        for c in ternary_prisms(tuple(sizes[i] for i in keep)):
            f.add(*(-lookup[v] for v in c))
    for w,v in border.items():f.add(-v,member[w])
    bound(f,list(border.values()),1+sum(q-1 for q in sizes)+sum((sizes[i]-1)*(sizes[j]-1) for i,j in combinations(axes,2)))
    if hi:
        limit=hi if type(hi) is int else 88
        bound(f,list(member.values()),limit)
    def rules(obs,keep,whole=False):
        for u,v in obs.items():
            alts=[[obs[w] for w in neighbors(u,j,sizes[i])] for j,i in enumerate(keep)]
            for j,i in enumerate(keep):
                if i<t and u[j]<2:f.add(-v,*alts[j])
                elif whole:f.add(-v,*alts[j],border[u])
            for j,k in combinations(range(len(keep)),2):
                f.add(-v,*alts[j],*alts[k])
    rules(member,axes,True)
    if anchor=='top':
        # max private support in H is at least t-1.
        u=(0,)*m+(2,)*(t-m)+(0,)*(5-t)
        f.add(member[u])
        for w,v in member.items():
            if sum(k<2 for k in w[:t])>m:f.add(-v)
    for keep in combinations(axes,4):
        other=next(j for j in axes if j not in keep)
        obs=project(member,keep)
        rules(obs,keep)
        forbid_pseudocube(f,obs,False)
        options=[]
        bad={}
        for u,v in obs.items():
            b=f.var();bad[u]=b
            f.add(-b,v)
            flags=[]
            for j,i in enumerate(keep):
                if i<t and u[j]<2:continue
                alts=[obs[k] for k in neighbors(u,j,sizes[i])]
                r=f.var();flags.append(r);options.append(r)
                f.add(-r,b);f.add(-v,*alts,r)
                for z in alts:f.add(-r,-z)
                if anchor=='missing' and other>=4 and t>=4:
                    if sum(x<2 for x in u)>m:f.add(-r)
            f.add(-b,*flags)
            for x in range(sizes[other]):
                w=u[:other]+(x,)+u[other:]
                f.add(-b,-member[w],border[w])
                f.add(-b,-member[w],*(member[k] for k in neighbors(w,other,sizes[other])))
        f.add(*options)
        if anchor=='missing' and other==4:
            u=(2,)+(0,)*m+(2,)*(3-m)
            f.add(obs[u]);f.add(-obs[(0,)+u[1:]]);f.add(-obs[(1,)+u[1:]])
            f.add(member[u+(0,)])
        for a,b in combinations(range(4),2):
            # Two complementary directions (bit and other) move at a
            # deficit. Two actual distinct labels at 'other' force a pair
            # at this context in the boundary.
            for c in combinations(range(sizes[other]),2):
                reached={p:f.var() for p in box((keep[a],keep[b]))}
                for u,v in bad.items():
                    f.add(-v,*(-member[u[:other]+(x,)+u[other:]] for x in c),reached[u[a],u[b]])
                for cyc in cycles((sizes[keep[a]],sizes[keep[b]])):
                    f.add(*(-reached[p] for p in cyc))
            if enhance:
                for x,y in product(cycles((sizes[keep[a]],sizes[keep[b]])),cycles(tuple(sizes[i] for j,i in enumerate(keep) if j not in (a,b)))):
                    idx=(a,b)+tuple(j for j in range(4) if j not in (a,b))
                    f.add(*(-obs[projection(p+q,[idx.index(l) for l in range(4)])] for p in x for q in y))
        # Sum of ranks of boundary slices over the omitted coordinate.
        charges=[]
        for u,v in bad.items():
            charges.append(v)
            if sizes[other]==3:
                second=f.var()
                f.add(-v,*(-member[u[:other]+(x,)+u[other:]] for x in range(3)),second)
                charges.append(second)
        bound(f,charges,(sizes[other]-1)*(1+sum(sizes[i]-1 for i in keep)))
    f.write(path)
    return list(member),f.variables,f.clauses

def experiment(task):
    a,m,b,sec=task;stem=f'half-{a}-{m}-{int(b)}'
    words,*stats=encode(stem+'.cnf',m=m,anchor=a,hi=b,enhance=True)
    print(stem,stats,flush=True)
    status=run(stem,sec,False)
    if status==10:
        vals={int(v) for line in open(stem+'.log') if line.startswith('v ') for v in line.split()[1:] if int(v)>0}
        H=[w for i,w in enumerate(words,1) if i in vals]
        D=[u for u in H if any(not any(v[:j]+v[j+1:]==u[:j]+u[j+1:] and v[j]!=u[j] for v in H) for j in range(5))]
        for rows,k in [(D,3),(H,4)]:
            for axes in combinations(range(5),k):assert not core([projection(w,axes) for w in rows])
        print(stem,'SAT',len(H),len(D),flush=True)
        Path(stem+'.json').write_text(json.dumps(H))
if __name__=='__main__':
    from multiprocessing import get_context
    from concurrent.futures import ProcessPoolExecutor
    import sys
    tasks=[(a,m,b,int(sys.argv[1])) for a in ['missing','top'] for m in (range(4) if a=='missing' else (4,5)) for b in (False,)] + [('top',5,87,int(sys.argv[1]))]
    with ProcessPoolExecutor(7,mp_context=get_context('fork')) as pool:list(pool.map(experiment,tasks))
