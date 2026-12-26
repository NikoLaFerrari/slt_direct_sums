from smallparity import *
from math import comb
from time import perf_counter as clock
def graph_sets(m,n,maximum):
    # Sort rows, then minimize over column permutations.
    choices=[i for i in range(1<<n) if i.bit_count()>=2]
    choices.sort(key=lambda i:(i.bit_count(),i))
    def rec(k,lo,u,seen,odd,left):
        if k==m:
            if not odd and seen==(1<<n)-1:yield u
            return
        if left<odd.bit_count()+2*(n-seen.bit_count()):return
        for j in range(lo,len(choices)):
            z=choices[j]
            if z.bit_count()*(m-k)>left:break
            yield from rec(k+1,j,u+(z,),seen|z,(odd&~z)|(z&~seen),left-z.bit_count())
    ps=[]
    for p in permutations(range(n)):
        ps.append([sum(1<<p[i] for i in bits(z)) for z in range(1<<n)])
    seen=set()
    for rows in rec(0,0,(),0,0,maximum):
        if rows in seen:continue
        for p in ps:seen.add(tuple(sorted([p[z] for z in rows],key=lambda x:(x.bit_count(),x))))
        g=sum(z<<(n*i) for i,z in enumerate(rows))
        pp=[divmod(e,n) for e in bits(g)]
        if any(core(c) for c in eqparts(pp)):continue
        sg=[]
        for p in permutations(range(m)):
            if any(rows[i].bit_count()!=rows[p[i]].bit_count() for i in range(m)):continue
            for b in ps:
                if all(rows[p[i]]==b[rows[i]] for i in range(m)):
                    sg.append(tuple(p[i]*n+(b[1<<j].bit_length()-1) for i,j in product(range(m),range(n))))
        yield g,sg

def combinations_T(m,n,k,cut):
    maximum=(cut-1)//2
    for g,sym in graph_sets(m,n,maximum):
        edges=tuple(bits(g))
        pp=[divmod(e,n) for e in edges]
        poss=[]
        h=g
        test=[((1<<n)-1)<<(n*i) for i in range(m)]
        test.extend(sum(1<<(n*i+j) for i in range(m)) for j in range(n))
        while h:
            if h.bit_count()<=cut-1-4*(k-1) and all((h&mask).bit_count()!=1 for mask in test):poss.append(h)
            h=(h-1)&g
        poss=sorted(poss,key=lambda t:(t.bit_count(),t))
        if not poss:continue
        order={v:i for i,v in enumerate(poss)}
        perm=[[order[sum(1<<f[i] for i in bits(h))] for h in poss] for f in sym]
        sub=[(sum(1 for x in test[:m] if x&h),sum(1 for x in test[m:] if x&h)) for h in poss]
        def rec(prev,x,y,rem,c0,c1):
            t=k-len(prev);low=prev[-1] if prev else 0
            if rem<2*(g^x).bit_count()+(x^y).bit_count():return
            if max(c0,c1)+2*t>maximum:return
            if not t:
                if y==g and min(c0,c1)>=9:
                    if any(tuple(sorted(f[i] for i in prev))<prev for f in perm):return
                    yield tuple(poss[i] for i in prev)
                return
            for i in range(low,len(poss)):
                h=poss[i];cost=h.bit_count()
                if cost*t>rem:break
                if not prev and any(f[i]<i for f in perm):continue
                if t==1 and h|y!=g:continue
                yield from rec(prev+(i,),x|h,y|(x&h),rem-cost,c0+sub[i][0],c1+sub[i][1])
        for layers in rec(tuple(),0,0,cut-1,0,0):
            T=tuple((*divmod(e,n),i) for i,h in enumerate(layers) for e in bits(h))
            other=[list({(t[d],t[2]) for t in T}) for d in (0,1)]
            if any(any(core(c) for c in eqparts(p)) for p in other):continue
            yield T
def xy_patterns(T):
    c=eqparts(T)
    return (len(T),tuple(sorted(map(len,c))))
def execute(spec):
    m,n,k,cut=spec;t=clock();total=Counter(); reduced=Counter();lookup={}
    samples=[]
    for T in combinations_T(m,n,k,cut):
        p=eqparts(T);sig=(len(T),tuple(sorted(map(len,p))))
        total['raw']+=1
        if any(core(c) for c in p):continue
        total['independent']+=1
        if len(p)>8:
            extra=True
        else:extra=constraints(T,cut)
        if not extra:continue
        total['parity']+=1;reduced[sig]+=1;samples.append(T)
    out=f'set{cut}-{m}{n}{k}.json'
    json.dump(samples,open(out,'w'),separators=(',',':'))
    print(spec,total,'types',len(reduced),reduced.most_common(5),round(clock()-t,2),flush=True)
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    from multiprocessing import get_context
    cuts=list(map(int,sys.argv[1:]))
    items=[(*w,cut) for cut in cuts for w in combinations_with_replacement(range(4,(cut-1)//4+1),3)]
    with ProcessPoolExecutor(9,mp_context=get_context('fork')) as pool:list(pool.map(execute,items))
