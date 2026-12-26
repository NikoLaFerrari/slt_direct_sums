from pathlib import Path
src=Path('filtered8.py').read_text()
a=src.index('def test_transfer')
b=src.index('def code(T,cut',a)
src=src[:a]+'''def test_transfer(sets,labs,active):
    for i,a,w in active:
            parts=sets[i]
            for s in (0,1):
                f,g=labs[i][s],labs[i][1-s]
                for x in set(f)-{f[a]}:
                    ok=None
                    for y in set(g)-{g[a]}:
                        cand=[b for b in range(len(f)) if a!=b and f[b]!=x and g[b]!=y]
                        par={tuple(labs[j][s][z[j]] for j in range(3) if j!=i) for z in w if any(z[:i]+(b,)+z[i+1:] in parts[b] for b in cand)}
                        ok=par if ok is None else ok&par
                        if not ok:return False
    return True
''' +src[b:]
src=src.replace('    for i,parts in enumerate(sets):','    active=[]\n    for i,parts in enumerate(sets):',1)
src=src.replace('if maximum(w)<16:\n                live[i]','if maximum(w)<16:\n                active.append((i,a,w))\n                live[i]')
a=src.index('    for p in terms:')
b=src.index("    if not all(live):return 'partial'",a)
src=src[:a]+'''    for p in terms:
        if maximum(p)>=4*len(p):continue
        for i in range(3):
            values={w[i] for w in p}
            for a in values:
                ws=[w for w in p if w[i]==a]
                if len(ws)<4:continue
                ps=core({w[:i]+w[i+1:] for w in ws})
                if ps:
                    live[i]&=D[i][2][a]
                    active.append((i,a,[w for w in ws if w[:i]+w[i+1:] in ps]))
''' +src[b:]
src=src.replace('test_transfer(sets,labs,maximum)','test_transfer(sets,labs,active)')
src=src.replace("    for T in combinations_T(*map(int,str(n)),cut):","    for T in json.load(open(f'set{cut}-{n}.json')):\n        T=list(map(tuple,T))")
src=src.replace('fixsimple{','prism{').replace('for m,n,k in combinations_with_replacement(range(4,(cut-1)//4+1),3)','for m,n,k in combinations_with_replacement(range(4,(cut-1)//4+1),3) if __import__("os").path.exists(f"set{cut}-{m}{n}{k}.json")')
Path('filtered9.py').write_text(src)
