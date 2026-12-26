from smallparity import *
from small_test import tables
from time import perf_counter as clock
def rectangle(p,tab):
 a,b=tab
 # For every alternate first and second label, the other joint
 # labels must include one avoiding both.
 return all(any(i!=p and a[i]!=x and b[i]!=y for i in range(len(a))) for x in set(a)-{a[p]} for y in set(b)-{b[p]})
@lru_cache(None)
def prepare(n):
    ts=tables(n)
    full=(1<<len(ts))-1
    rect=[sum(1<<j for j,t in enumerate(ts) if rectangle(i,t)) for i in range(n)]
    sing=[sum(1<<j for j,t in enumerate(ts) if any(len(set(a))==2 and a.count(a[i])==1 for a in t)) for i in range(n)]
    fix={}
    for mask in range(1<<n):
        for s in (0,1):fix[s,mask]=sum(1<<j for j,t in enumerate(ts) if len({t[s][i] for i in bits(mask)})<=1)
    return ts,full,rect,sing,fix
def cycle(p,a,b):
    # rank2 if the observed bipartite graph has a cycle
    groups=list(range(len(a)+len(b)))
    for i,j in {(a[k],b[l]) for k,l in p}:
        x=groups[i];y=groups[len(a)+j]
        if x==y:return True
        groups=[x if z==y else z for z in groups]
    return False
@lru_cache(maxsize=16384)
def relgraph(pair,n,m):
    left=prepare(n);right=prepare(m)
    # Filled lazily on the requested first index only
    return {}
@lru_cache(maxsize=300000)
def block(pair,n,m,side,a):
    return sum(1<<k for k,t in enumerate(prepare(m)[0]) if not cycle(pair,a,t[side]))
def code(T,cut,records=False,boxes=None,opts=None):
    sizes=tuple(max(w[j] for w in T)+1 for j in range(3))
    D=[prepare(n) for n in sizes]
    live=[u[1] for u in D]
    all2=[(0,1),(0,2),(1,2)]
    sets=[[[w for w in T if w[j]==a] for a in range(sizes[j])] for j in range(3)]
    def bits_in(rows,i):return sum(1<<a for a in {t[i] for t in rows})
    terms=sorted(eqparts(T),key=len)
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
    # all labels occupy at least four cells. A singleton binary endpoint
    # requires a residual superadditive witness at that exact symbol.
    for i,parts in enumerate(sets):
        for a,w in enumerate(parts):
            if maximum(w)<24:
                live[i]&=~D[i][3][a]
            if maximum(w)<12:
                live[i]&=D[i][2][a]
                for j in range(3):
                    if i==j:continue
                    p=bits_in(w,j)
                    live[j]&=D[j][4][0,p]|D[j][4][1,p]
    if not all(live):return 'level'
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
    if not all(live):return 'partial' 
    # Any chain with cost too high must have one side constant.
    restrict={}
    for i,j in all2:
        pairs=tuple(sorted({(w[i],w[j]) for w in T}))
        for c in eqparts(pairs):
            union=[w for w in T if (w[i],w[j]) in c]
            if maximum(union)>=12*len(c):continue
            u,v=bits_in(c,0),bits_in(c,1)
            live[i]&=D[i][4][0,u]|D[i][4][1,u]
            live[j]&=D[j][4][0,v]|D[j][4][1,v]
            if u.bit_count()>=2 and v.bit_count()>=2:
                restrict.setdefault((i,j),[]).append((u,v))
    if not all(live):return 'chain'
    sectors=[]
    for p in terms:
        if maximum(p)>=6*len(p):continue
        support=tuple(bits_in(p,i) for i in range(3))
        consts=[[D[i][4][s,support[i]] for i in range(3)] for s in (0,1)]
        forced=not any(all(t&x for t,x in zip(part,live)) for part in consts)
        sectors.append((p,support,forced))
    # On a three-part line of boxes, two are equal or differ at only
    # one position. If all three are different, their one changing axis
    # is common, since each pair intersects in at least half the box.
    # Projection away from it leaves a product, hence total rank <= 3.
    pts={}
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
    sectors.sort(key=lambda t:(not t[2],-len(t[0])))
    # For rank sum at most two, if both sides must be nonconstant,
    # every projected pair in each side is acyclic.
    def eq(i,a,j,b):return all(any((D[i][4][s,u]>>a&1) and (D[j][4][s,v]>>b&1) for s in (0,1)) for u,v in restrict.get((i,j),[]))
    def acy(i,a,j,can):
        for C,support,forced in sectors:
            if not forced:continue
            if min(support[i].bit_count(),support[j].bit_count())<2:continue
            pair=tuple(sorted({(w[i],w[j]) for w in C}))
            if len(pair)<=3:continue
            for s in (0,1):
                aa=D[i][0][a][s]
                if len({aa[z[0]] for z in pair})==1:continue
                can&=block(pair,sizes[i],sizes[j],s,aa)
                if not can:return 0
        for u,v in restrict.get((i,j),[]):
            can&=D[j][4][0 if D[i][4][0,u]>>a&1 else 1,v]
        return can
    for a in bits(live[0]):
        B=acy(0,a,1,live[1])
        if not B:continue
        C=acy(0,a,2,live[2])
        if not C:continue
        for b in bits(B):
            for c in bits(acy(1,b,2,C)):
                T0=(a,b,c)
                if not all(eq(i,T0[i],j,T0[j]) for i,j in all2):continue
                labs=[D[i][0][x] for i,x in enumerate(T0)]
                good=True
                for ps,patt,forced in sectors:
                    if forced:continue
                    if any(all(D[i][4][s,patt[i]]>>T0[i]&1 for i in range(3)) for s in (0,1)):continue
                    if any(cycle([(w[i],w[j]) for w in ps],labs[i][s],labs[j][s]) for s in (0,1) for i,j in all2):good=False;break
                if good:
                    for R in protected:
                        if all(any(cycle([(w[i],w[j]) for w in R],labs[i][s],labs[j][s]) for i,j in all2) for s in (0,1)):good=False;break
                if good and charges and opts is not None:
                    charge=0
                    for z,rs in charges.items():
                        if any(all(any(cycle([(w[i],w[j]) for w in R],labs[i][s],labs[j][s]) for i,j in all2) for s in (0,1)) for R in rs):
                            charge|=1<<z
                    good=any(not h&~nonbox and sum(len(terms[i]) for i in bits(h&charge))<2*spare for h in opts)
                if good:return labs if records else True
    return 'joint'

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
                x=code(T,cut,True,b,[y[0] for y in cases])
                if isinstance(x,list):possible.append((b,x))
            if possible:out.append((T,possible))
            else:r='matched'
        stats[r]+=1
    if out:json.dump(out,open('charged'+fn,'w'))
    print(n,cut,stats,clock()-start,flush=True)
    return stats
if __name__=='__main__':
    from multiprocessing import get_context
    from concurrent.futures import ProcessPoolExecutor
    items=[(n,cut) for cut in map(int,sys.argv[1:]) for n in (444,445,455,555,446,456,466,556,566,666,447,457,467,477,557,567,577,667,677,777) if __import__("os").path.exists(f"set{cut}-{n}.json")]
    with ProcessPoolExecutor(5,mp_context=get_context('fork')) as p:list(p.map(test,items))
