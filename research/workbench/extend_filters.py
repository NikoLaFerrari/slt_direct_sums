from pathlib import Path
src=Path('table_filter.py').read_text()
src=src.replace('def code(T,cut,records=False):','def code(T,cut,records=False,boxes=None):')
src=src.replace('    # all labels occupy', '''    terms=sorted(eqparts(T),key=len)
    owner={w:i for i,c in enumerate(terms) for w in c}
    nonbox=0 if boxes is None else boxes
    weights={w: (3 if nonbox>>owner[w]&1 else 2) for w in T}
    spare=2*cut-sum(weights.values())
    if spare<=0:return 'size'
    def maximum(w):
        low=sum(weights[z] for z in w)
        if boxes is not None and all(weights[z]==2 for z in w):
            return low
        return low+spare-0.1
    # all labels occupy''')
src=src.replace('if cut-len(T)+len(w)<=12:', 'if maximum(w)<24:').replace('if cut-len(T)+len(w)<=6:', 'if maximum(w)<12:')
src=src.replace('if 2*len(pairs)+4*len(c)<cut:continue','''union=[w for w in T if (w[i],w[j]) in c]
            if maximum(union)>=12*len(c):continue''')
src=src.replace('for p in eqparts(T):\n        if len(T)+2*len(p)<cut:continue','for p in terms:\n        if maximum(p)>=6*len(p):continue')
src=src.replace('    if not all(live):return \'level\'','''    if not all(live):return 'level'
    # Any word in the entire fiber above a box carrying a k-position
    # projection with known rank sum k-1 is saturated on both sides.
    # An unassigned position whose entire symbol list here is one label
    # must allow moves avoiding any one new label on each side.
    for p in terms:
        if maximum(p)>=3*len(p):continue
        for i in range(3):
            values={w[i] for w in p}
            if len(values)!=1:continue
            u=tuple(j for j in range(3) if j!=i)
            if core(list({(w[u[0]],w[u[1]]) for w in p})):
                live[i]&=D[i][2][next(iter(values))]
    if not all(live):return 'partial' ''')
src=src[:src.index('def test(inp)')]+'''
def test(inp):
    n,cut=inp;fn=f'set{cut}-{n}.json'
    ds=json.load(open(fn))
    stats=Counter();out=[]
    start=clock()
    for points in ds:
        T=list(map(tuple,points));r=code(T,cut)
        if r==True:
            cases=constraints(T,cut)
            possible=[]
            for b,masks,ls in cases:
                x=code(T,cut,True,b)
                if isinstance(x,list):possible.append((b,x))
            if possible:out.append((T,possible))
            else:r='matched'
        stats[r]+=1
    if out:json.dump(out,open('match'+fn,'w'))
    print(n,cut,stats,clock()-start,flush=True)
    return stats
if __name__=='__main__':
    from multiprocessing import get_context
    from concurrent.futures import ProcessPoolExecutor
    items=[(n,cut) for n in (444,445,455) for cut in (24,25,26,27,28)]
    with ProcessPoolExecutor(5,mp_context=get_context('fork')) as p:list(p.map(test,items))
'''
Path('filtered2.py').write_text(src)
