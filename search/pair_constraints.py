"""Necessary two-input support conditions for eight-position (3,3) joint profiles."""
from itertools import combinations, product

def changes(table, a, b):
    return {i for i in (0,1) if table[i][a]!=table[i][b]}

def add_pair_filters(form, rows, variables, tables):
    for i,j in combinations(range(len(tables)),2):
        sx,sy=len(tables[i][0]),len(tables[j][0])
        present={(a,b):form.var() for a,b in product(range(sx),range(sy))}
        support={t:[] for t in present}
        for w in rows:
            support[w[i],w[j]].append(variables[w])
        for key,v in present.items():
            for n in support[key]:form.add(-n,v)
            form.add(-v,*support[key])
        # Each of the two pure ternary inputs of a marginal has full joint
        # support with the other, in the smallest (four ternary) batch.
        if sx==sy==3 and sum(len(t[0])==3 for t in tables)==4:
            if any(len(set(tables[i][s]))==len(set(tables[j][s]))==3 for s in (0,1)):
                for v in present.values():form.add(v)
        forced={}
        for fixed,n,m,table,transposed in [(a,sy,sx,tables[j],False) for a in range(sx)]+[
                (b,sx,sy,tables[i],True) for b in range(sy)]:
            def at(x):
                return present[x,fixed] if transposed else present[fixed,x]
            for a,b in combinations(range(n),2):
                degree_two=form.var()
                others=[at(c) for c in range(n) if c not in (a,b)]
                form.add(-at(a),-at(b),*others,degree_two)
                moved=changes(table,a,b)
                if len(moved)==2:
                    form.add(-degree_two)
                else:
                    for c in (a,b):
                        edge=(c,fixed) if transposed else (fixed,c)
                        forced.setdefault((edge,transposed,next(iter(moved))),[]).append(degree_two)
        for edge in present:
            for s in (0,1):
                for left,right in product(forced.get((edge,False,s),[]),forced.get((edge,True,1-s),[])):
                    form.add(-left,-right)
