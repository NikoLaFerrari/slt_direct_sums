from itertools import product,combinations
from search_ds import Formula,forbid_pseudocube,core
from sat_jobs import run
from pathlib import Path
import json
def encode(n,path,layers=2,rank=True,mandatory=True,owner=True,central_exact=False,tag_moves=True,constant=False):
    f=Formula()
    sizes=[3]*n+[layers+1]
    obs={w:f.var() for w in product(*(range(v) for v in sizes))}
    for w,v in obs.items():
        binary=2 not in w[:n]
        if w[-1]==layers:
            if binary:
                f.add(v)
                f.add(*(obs[w[:n]+(j,)] for j in range(layers)))
            elif central_exact:f.add(-v)
        elif tag_moves:f.add(-v,*(obs[w[:n]+(j,)] for j in range(layers+1) if j!=w[-1]))
        for i in range(n):
            if mandatory and w[i]<2:
                f.add(-v,*(obs[w[:i]+(a,)+w[i+1:]] for a in range(3) if a!=w[i]))
        if owner and w[-1]!=layers and binary:
            for j in range(w[-1]): f.add(-v,-obs[w[:n]+(j,)])
    if constant:f.add(obs[(0,)*(n+1)])
    if rank:forbid_pseudocube(f,obs,False)
    f.write(path)
    return list(obs)
def trial(it):
    n,layers,owner,exact,tag=it
    stem=f'extension-{n}-{layers}-{int(owner)}{int(exact)}{int(tag)}'
    words=encode(n,stem+'.cnf',layers,owner=owner,central_exact=exact,tag_moves=tag)
    r=run(stem,90,False)
    if r==10:
        vals={int(v) for line in open(stem+'.log') if line.startswith('v ') for v in line.split()[1:] if int(v)>0}
        H=[w for i,w in enumerate(words,1) if i in vals]
        assert not core(H)
        Path(stem+'.json').write_text(json.dumps(H))
        print(stem,len(H),flush=True)
if __name__=='__main__':
    from concurrent.futures import ThreadPoolExecutor
    items=[(n,t,o,x,a) for n in (1,2,3) for t in (2,3) for o,x,a in [(False,False,True),(True,True,True),(False,False,False)]]
    with ThreadPoolExecutor(4) as p:list(p.map(trial,items))
