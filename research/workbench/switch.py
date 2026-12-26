from pathlib import Path
src=Path('filtered5.py').read_text()
i=src.index('def code(T,cut')
src=src[:i]+'''def test_transfer(sets,labs,maximum):
    for i,parts in enumerate(sets):
        for a,w in enumerate(parts):
            if maximum(w)>=16:continue
            for s in (0,1):
                f,g=labs[i][s],labs[i][1-s]
                # For an absent alternative x to F, at a fixed f
                # every alternative y on the G side must be avoidable.
                for x in set(f)-{f[a]}:
                    ok=None
                    for y in set(g)-{g[a]}:
                        cand=[b for b in range(len(f)) if a!=b and f[b]!=x and g[b]!=y]
                        par={tuple(labs[j][s][z[j]] for j in range(3) if j!=i) for z in w if any(z[:i]+(b,)+z[i+1:] in parts[b] for b in cand)}
                        ok=par if ok is None else ok&par
                        if not ok:return False
    return True
''' +src[i:]
src=src.replace('if good:return labs','if good and test_transfer(sets,labs,maximum):return labs').replace("'less'+fn","'switch'+fn")
Path('filtered6.py').write_text(src)
