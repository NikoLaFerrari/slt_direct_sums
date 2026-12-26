"""Generate necessary conditions for rank-three traces with six nonconstant inputs."""
from itertools import product,combinations,permutations
from collections import defaultdict, Counter
from search_ds import Formula,forbid_pseudocube
from rank_budget import bound
from fill_residual import add_rank_three
def encode(shape,path,anchor=None,full_rank=True,project_three=True):
    # P = always active ternary, Q = always active quaternary
    sizes=tuple(dict(P=3,Q=4,T=3,B=2)[k] for k in shape)
    axes=range(len(shape))
    f=Formula()
    rows={w:f.var() for w in product(*(range(n) for n in sizes))}
    potential={w:[ [w[:i]+(a,)+w[i+1:] for a in range(n) if a!=w[i]] for i,n in enumerate(sizes)] for w in rows}
    for i,n in enumerate(sizes):
        for a in range(n):f.add(*(v for w,v in rows.items() if w[i]==a))
    for w,v in rows.items():
        others=[[rows[u] for u in group] for group in potential[w]]
        for j,k in enumerate(shape):
            if k in 'PQ' or (k=='T' and w[j]<2):
                f.add(-v,*others[j])
        for js in combinations(axes,len(shape)-4):
            f.add(-v,*(u for j in js for u in others[j]))
    # Normalize a row having the largest number of private T labels
    t=shape.count('T')
    if t:
        opts=[]
        for m in range(1,t+1):
            if anchor is not None and m!=anchor:continue
            if len(shape)-t+m<5:continue
            v=f.var();opts.append(v)
            word=tuple(2 if k=='T' and shape[:i].count('T')>=m else 0 for i,k in enumerate(shape))
            f.add(-v,rows[word])
            for w,x in rows.items():
                if sum(a<2 for k,a in zip(shape,w) if k=='T')>m:f.add(-v,-x)
        f.add(*opts)
    # A missing direction on a triple forces a pseudocube on the
    # complementary triple. Hence every other direction has two destinations.
    if project_three and len(shape)==6:
        for keep in combinations(axes,3):
            cells=defaultdict(list)
            for w,v in rows.items():cells[tuple(w[i] for i in keep)].append(v)
            seen={u:f.var() for u in cells}
            for u,items in cells.items():
                for x in items:f.add(-x,seen[u])
                f.add(-seen[u],*items)
            for u,v in seen.items():
                neighbors=[[seen[u[:j]+(a,)+u[j+1:]] for a in range(sizes[i]) if a!=u[j]] for j,i in enumerate(keep)]
                for j,i in enumerate(keep):
                    if shape[i] in 'PQ' or (shape[i]=='T' and u[j]<2):continue
                    for k in range(3):
                        if k==j:continue
                        for z in range(len(neighbors[k])):
                            f.add(-v,*neighbors[j],*neighbors[k][:z],*neighbors[k][z+1:])
    if full_rank:add_rank_three(f,sizes,list(rows.items()))
    f.write(path)
    return f.variables,f.clauses

if __name__=='__main__':
    from sat_jobs import run
    from multiprocessing import get_context
    from concurrent.futures import ProcessPoolExecutor
    import sys
    def test(arg):
        k,anchor,sec=arg;stem=f'small-{k}-{anchor}'
        stats=encode(k,stem+'.cnf',anchor)
        print(stem,stats,flush=True)
        return run(stem,sec)
    tasks=[(k,a,int(sys.argv[1])) for k in sys.argv[2:] for a in (k.count('T')-1,k.count('T'))]
    with ProcessPoolExecutor(8,mp_context=get_context('fork')) as pool:list(pool.map(test,tasks))
