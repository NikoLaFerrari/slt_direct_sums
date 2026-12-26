from pathlib import Path
src=Path('six_strong.py').read_text()
pos=src.index("    for keep in combinations(axes,4):")
src=src[:pos]+'''    for i,k in enumerate(shape):
        if k not in "PQ":continue
        rest=tuple(j for j in axes if i!=j)
        merged=obs(rest)
        cost=[]
        for u,v in merged.items():
            vals=[rows[u[:i]+(a,)+u[i:]] for a in range(sizes[i])]
            cost.append(v)
            for z in range(3,sizes[i]+1):
                q=f.var();cost.append(q)
                for cs in combinations(vals,z):f.add(*(-t for t in cs),q)
        cap=1+sum(sizes[j]-1 for j in rest)+sum((sizes[j]-1)*(sizes[k]-1) for j,k in combinations(rest,2))
        bound(f,cost,(sizes[i]-1)*cap)
        for x,y in combinations(range(sizes[i]),2):
            dup={}
            for u in box(rest):
                a=f.var();dup[u]=a
                f.add(-rows[u[:i]+(x,)+u[i:]],-rows[u[:i]+(y,)+u[i:]],a)
            bound(f,list(dup.values()),cap)
    # Match the cycles on the complementary pure/bit or pure/T pair.
    # With a ternary pure direction and a bit, one may normalize the
    # nonempty occupied pure levels to contain 0 and 1 throughout.
''' +src[pos:]
pos=src.index('        if caps:')
src=src[:pos]+'''            elif shape[4:]=='PB':
                for p in (0,1):
                    for z in (0,1):f.add(rows[u+(p,z)])
            elif shape[4:]=='TP':
                f.add(rows[u+(0,0)])
                f.add(rows[u+(0,1)])
''' +src[pos:]
Path('pure6.py').write_text(src[:src.index("if __name__=='__main__'")])
