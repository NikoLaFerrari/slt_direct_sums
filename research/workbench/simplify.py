from pathlib import Path
src=Path('filtered6.py').read_text().replace('maximum(w)<24','maximum(w)<2*cut').replace('maximum(union)>=12*len(c)','maximum(union)>=((cut/2)*len(c))').replace('maximum(p)>=6*len(p)','maximum(p)>=((cut/4)*len(p))')
src=src.replace('return low+spare-0.1','return low+spare-0.01')
i=src.index('def test(inp):')
src=src[:i]+'''from big_cube import combinations_T,clock
def test(inp):
    n,cut=inp
    stats=Counter();out=[]
    start=clock()
    for T in combinations_T(*map(int,str(n)),cut):
        p=eqparts(T)
        if any(core(c) for c in p):continue
        r=code(T,cut)
        if r==True:
            stats['tables']+=1
            cases=constraints(T,cut)
            if not cases:r='parity'
            else:
                possible=[]
                for b,masks,ls in cases:
                    x=code(T,cut,True,b)
                    if isinstance(x,list):possible.append((b,x))
                if possible:out.append((T,possible))
                else:r='matched'
        stats[r]+=1
    if out:json.dump(out,open(f'simpl{cut}-{n}.json','w'))
    print(n,cut,stats,clock()-start,flush=True)
    return stats
if __name__=='__main__':
    from multiprocessing import get_context
    from concurrent.futures import ProcessPoolExecutor
    items=[(m*100+n*10+k,cut) for cut in map(int,sys.argv[1:]) for m,n,k in combinations_with_replacement(range(4,(cut-1)//4+1),3)]
    with ProcessPoolExecutor(10,mp_context=get_context('fork')) as p:list(p.map(test,items))
'''
Path('filtered7.py').write_text(src)
