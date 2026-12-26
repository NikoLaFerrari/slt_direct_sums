from pathlib import Path
src=Path('filtered3.py').read_text()
a=src.index('    pts={}')
b=src.index('    sectors.sort',a)
src=src[:a]+'''    pts={}
    protected=[]
    charges={}
    if boxes is not None:
        for w in T:
            for j in range(3):pts.setdefault((j,w[:j]+w[j+1:]),[]).append(owner[w])
        for ls in set(tuple(sorted(c)) for c in pts.values()):
            if len(ls)!=3:continue
            bad=[i for i in ls if nonbox>>i&1]
            R=[w for i in set(ls) for w in terms[i]]
            if not bad:protected.append(R)
            if len(bad)==1:charges.setdefault(bad[0],[]).append(R)
''' + src[b:]
src=src.replace('boxes=None):','boxes=None,opts=None):')
idx=src.index('                if good:return labs')
src=src[:idx]+'''                if good and charges and opts is not None:
                    charge=0
                    for z,rs in charges.items():
                        if any(all(any(cycle([(w[i],w[j]) for w in R],labs[i][s],labs[j][s]) for i,j in all2) for s in (0,1)) for R in rs):
                            charge|=1<<z
                    good=any(not h&~nonbox and sum(len(terms[i]) for i in bits(h&charge))<2*spare for h in opts)
''' + src[idx:]
src=src.replace('x=code(T,cut,True,b)','x=code(T,cut,True,b,[y[0] for y in cases])')
src=src.replace("'new'+fn","'charged'+fn")
src=src.replace('for n in (444,445,455) for cut in (24,25,26,27,28)','for cut in map(int,sys.argv[1:]) for n in (444,445,455,555,446,456,466,556,566,666,447,457,467,477,557,567,577,667,677,777) if __import__("os").path.exists(f"set{cut}-{n}.json")')
Path('filtered4.py').write_text(src)
