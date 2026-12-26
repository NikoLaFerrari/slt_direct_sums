"""One triple of ordinary coordinates, two varying parameters. Necessary tests."""
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
import math
from search_ds import Formula,forbid_pseudocube,projection,core
from sat_jobs import run
from rank_budget import bound

def encode(sizes,path,minimal=False,anchor=True,graph='any',zero=False,private=0):
    f=Formula()
    p,q,*ordinary=sizes
    words=list(product(*(range(n) for n in sizes)))
    selected={w:f.var() for w in words}
    axes=range(5)
    layers={(i,j):f.var() for i,j in product(range(p),range(q))}
    # Every active assignment at a pair of parameters may change each
    # ordinary coordinate. At full support, both parameter moves are compulsory.
    for w,v in selected.items():
        f.add(-v,layers[w[:2]])
        for i in axes:
            line=[selected[w[:i]+(a,)+w[i+1:]] for a in range(sizes[i]) if a!=w[i]]
            if i>=2 or all(w[2:]):
                f.add(-v,*line)
            if i>=2 and minimal:
                if minimal=='even':
                    if w[i]==0 and sizes[i]==3:f.add(-v,*(-u for u in line))
                else:
                    for x,y in combinations(line,2): f.add(-v,-x,-y)
        if any(a==0 for a in w[2:]) and private>0 and w[2:].count(0)>=private:
            for i in (0,1):
                f.add(-v,*(selected[w[:i]+(a,)+w[i+1:]] for a in range(sizes[i]) if a!=w[i]))
    for tag,v in layers.items():
        f.add(-v,*(u for w,u in selected.items() if w[:2]==tag and all(w[2:])))
        if zero:f.add(-v,selected[(*tag,0,0,0)])
        if graph=='full':f.add(v)
        if graph=='cycle':
            assert p==q
            f.add(v if (tag[0]-tag[1])%q in (0,1) else -v)
    for i,n in enumerate([p,q]):
        for a in range(n):f.add(*(v for t,v in layers.items() if t[i]==a))
    if anchor:
        # A nonzero label tuple and the two tag changes.
        f.add(selected[(0,0,1,1,1)])
        f.add(selected[(1,0,1,1,1)])
        f.add(selected[(0,(1 if graph!='cycle' else q-1),1,1,1)])
        # A 2x2 subgraph is optional. Its height-one vertices can be normalised later.
    # Exact DS bound.
    for keep in combinations(axes,4):
        cells=defaultdict(list)
        for w,x in selected.items():cells[projection(w,keep)].append(x)
        seen={u:f.var() for u in cells}
        for u,choices in cells.items():
            f.add(-seen[u],*choices)
            for x in choices:f.add(-x,seen[u])
        forbid_pseudocube(f,seen,False)
        # Saturated one-level parity across this projection:
        # a nonempty projection at rank 3 must have some row missing a direction.
        reasons=[]
        for u,v in seen.items():
            for j,i in enumerate(keep):
                if i>=2 and len(keep)==4:continue
                if all(x for k,x in zip(keep,u) if k>=2):continue
                r=f.var();reasons.append(r);f.add(-r,v)
                for a in range(sizes[i]):
                    if a!=u[j]: f.add(-r,-seen[u[:j]+(a,)+u[j+1:]])
        f.add(*reasons)
    f.write(path)
    return f.variables,f.clauses

def parse(sizes,path):
    words=list(product(*(range(n) for n in sizes)))
    vals={int(v) for line in open(path) if line.startswith('v ') for v in line.split()[1:] if int(v)>0}
    H=[w for i,w in enumerate(words,1) if i in vals]
    assert H and core(set(w[2:] for w in H))
    for keep in combinations(range(5),4):assert not core([projection(w,keep) for w in H])
    for w in H:
        for i in range(5):
            if i>=2 or all(w[2:]):
                assert any(w[:i]+(a,)+w[i+1:] in H for a in range(sizes[i]) if a!=w[i])
    return H

def trial(item):
    shape,graph,mode,zero,timeout=item
    sizes=tuple(map(int,shape))
    stem=f'motif-{shape}-{graph}-{int(mode)}{int(zero)}'
    stats=encode(sizes,stem+'.cnf',minimal=mode,graph=graph,zero=zero)
    print(stem,stats,flush=True)
    r=run(stem,timeout,False)
    if r==10:
        H=parse(sizes,stem+'.log')
        from pathlib import Path
        import json
        Path(stem+'.json').write_text(json.dumps(H))
        print(stem, 'FOUND',len(H),flush=True)
if __name__=='__main__':
    from multiprocessing import get_context
    from concurrent.futures import ProcessPoolExecutor
    items=[(s,g,m,z,400) for s,g,m,z in [
        ('22333','any',False,False),('23333','any',False,False),
        ('33333','any',False,False),('33333','any',True,False),
        ('33333','any',True,True),('33333','cycle',False,False),
        ('34333','any',True,False),('44333','any',True,True),
        ('33444','any',True,True),('44444','any',True,True),
        ('22444','any',False,False),('23444','any',False,False)]]
    with ProcessPoolExecutor(5,mp_context=get_context('fork')) as pool:list(pool.map(trial,items))
