from pathlib import Path
src=Path('filtered2.py').read_text()
src=src.replace('    sectors.sort(','''    # On a three-part line of boxes, two are equal or differ at only
    # one position. If all three are different, their one changing axis
    # is common, since each pair intersects in at least half the box.
    # Projection away from it leaves a product, hence total rank <= 3.
    pts={}
    protected=[]
    if boxes is not None:
        for w in T:
            for j in range(3):pts.setdefault((j,w[:j]+w[j+1:]),[]).append(owner[w])
        for ls in set(tuple(sorted(c)) for c in pts.values()):
            if len(ls)==3 and not any(nonbox>>i&1 for i in ls):
                protected.append([w for i in set(ls) for w in terms[i]])
    sectors.sort(''')
src=src.replace("                if good:return labs if records else True",'''                if good:
                    for R in protected:
                        if all(any(cycle([(w[i],w[j]) for w in R],labs[i][s],labs[j][s]) for i,j in all2) for s in (0,1)):good=False;break
                if good:return labs if records else True''')
src=src.replace("open('match'+fn", "open('new'+fn")
Path('filtered3.py').write_text(src)
