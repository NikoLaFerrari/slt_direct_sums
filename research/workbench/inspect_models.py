from itertools import product,combinations
from pathlib import Path
from collections import Counter, defaultdict
from search_ds import core
from projected_forcing import forest
import json
def model(stem,k):
    log=Path(stem+'.log')
    m={int(t) for l in log.read_text().splitlines() if l.startswith('v ') for t in l.split()[1:]}
    allh=product(*(range(3 if t=='T' else 2) for t in k))
    return [h for i,h in enumerate(allh,1) if i in m]
def inspect(H):
    n=len(H[0]);ax=range(n)
    print(len(H),'rank4',sum(bool(core({tuple(w[i] for i in js) for w in H})) for js in combinations(ax,4)))
    res=[]
    for j in ax:
        layers=defaultdict(set)
        for h in H:layers[h[:j]+h[j+1:]].add(h[j])
        p=sum(any(x<2 for x in s) for s in layers.values())
        eligible=[u for u,labels in layers.items() if len(labels)==3 and sum(any(u[:i]+(v,)+u[i+1:] in layers and 2 in layers[u[:i]+(v,)+u[i+1:]] for v in range(3) if v!=u[i]) for i in range(n-1))>=3]
        print(j,p,Counter(map(lambda u:sum(v<2 for v in u),eligible)))
        res.append((p,eligible))
    return res
if __name__=='__main__':
 for log in sorted(Path('.').glob('dense-*.log')):
    if not log.read_text().startswith('s SATISFIABLE'):continue
    print(log)
    hs=model(log.stem,log.stem.split('-')[1])
    inspect(hs)
    print(Counter(sum(x<2 for x in h) for h in hs))
    log.with_suffix('.json').write_text(json.dumps(hs)+'\n')
