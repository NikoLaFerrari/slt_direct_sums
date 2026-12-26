from pathlib import Path
f=Path('peelabc.py').read_text();i=f.index(' if extra:');f=f[:i]+''' if extra:
    def shat(indices,inputs):
        x=onion(K[i] for i in indices)
        z=sum(1<<j for j in inputs)
        vs=defaultdict(int)
        for w in bits(x):vs[w&z]|=1<<w
        if len(vs)!=2**len(inputs):return False
        for m in vs.values():
            KK=K.copy()
            for i in indices:KK[i]&=~m
            if peel(KK):return False
        return True
    for i,j in combinations(range(3),2):
        groups=defaultdict(list)
        for t,h in enumerate(T):groups[h[i],h[j]].append(t)
        for J in combinations(range(5),2):
            parent=list(range(6))
            for (y,x),ids in groups.items():
                if not shat(ids,J):continue
                a,b=parent[y],parent[x+3]
                if a==b:return 'pair'
                parent=[a if p==b else p for p in parent]
    for J in combinations(range(5),2):
        Q=[t for t in range(27) if shat([t],J)]
        if len(Q)>7:return 'card'
    for i in range(5):
        Q={t for t in range(27) if shat([t],[i])}
        while Q:
            R={t for t in Q if all(any(y in Q for y in p) for p in chg[t])}
            if R==Q:return 'single'
            Q=R
 return 'left'
from multiprocessing import get_context
if __name__=='__main__':
 with get_context('fork').Pool(int(sys.argv[2])) as pool:
    print(Counter(pool.starmap(solve,[(list(map(int,l.split())),True) for l in open(sys.argv[1])])))
'''
Path('peelabc2.py').write_text(f)
