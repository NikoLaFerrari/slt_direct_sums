from motif import *
from pathlib import Path
import json
def write(size,path,box=False):
    a,b,*ord=size
    n=len(size)
    r=n-2
    pts=set(product(*(range(k) for k in size)))
    f=Formula()
    R={w:f.var() for w in sorted(pts)}
    for w,v in R.items():
        for i,k in enumerate(size):
            if i>=2 or all(w[2:]):
                f.add(-v,*(R[w[:i]+(u,)+w[i+1:]] for u in range(k) if u!=w[i]))
    for i,k in enumerate(size[:2]):
        for a1 in range(k):f.add(*(v for w,v in R.items() if w[i]==a1))
    u=(0,0)+(1,)*r
    for p in (u,(1,0)+u[2:],(0,1)+u[2:]):f.add(R[p])
    if box:
        for i,k in enumerate(size[2:],2):
            for x,y in product(range(a),range(b)):
                flags=[f.var() for t in range(k)]
                for w,v in R.items():
                    if w[:2]==(x,y):f.add(-v,flags[w[i]])
                bound(f,flags,2)
    for S in combinations(range(n),r+1):
        m=defaultdict(list)
        for w,v in R.items():m[projection(w,S)].append(v)
        seen={u:f.var() for u in m}
        for u,items in m.items():
            f.add(-seen[u],*items)
            for x in items:f.add(-x,seen[u])
        forbid_pseudocube(f,seen,False)
    f.write(path)
    return list(R)
def task(t):
    s,box=t;size=tuple(map(int,s));stem=f'tagsmall-{s}-{box}'
    pts=write(size,stem+'.cnf',box)
    res=run(stem,300,False)
    if res==10:
        vals={int(v) for line in open(stem+'.log') if line.startswith('v ') for v in line.split()[1:] if int(v)>0}
        H=[w for i,w in enumerate(pts,1) if i in vals]
        assert H
        for S in combinations(range(len(size)),len(size)-1):
            if len(S)!=len(size)-1:continue
            assert not core([projection(w,S) for w in H])
        print(stem,len(H),flush=True);Path(stem+'.json').write_text(json.dumps(H))
if __name__=='__main__':
    from multiprocessing import get_context
    from concurrent.futures import ProcessPoolExecutor
    items=[(s,0) for s in ['223','333','343','443','553','663','334','444','554','3333','3433','4433','5533','3344','4444','5555']]+[(s,1) for s in ['4444','5555','33444','44444','55555']]
    with ProcessPoolExecutor(5,mp_context=get_context('fork')) as p:list(p.map(task,items))
