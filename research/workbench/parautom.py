from parfour import *
from math import factorial
from time import perf_counter
def add_color(s,l,labels):
    m=len(s)
    ix={(i,k):0 for k,z in enumerate(labels) for i in bits(z)}
    codes={p:i for i,p in enumerate(ix)}
    clusters=list(range(len(codes)))
    long=[]
    def line(ls):
        if not ls:return
        assert len(ls)>1
        if len(ls)==2:
            x,y=[clusters[j] for j in ls]
            if x!=y:
                for k,v in enumerate(clusters):
                    if v==y:clusters[k]=x
        if len(ls)>2:long.append(ls)
    for k,z in enumerate(labels):
        for c in l:line([codes[i,k] for i in c if z>>i&1])
    for i in range(m):line([v for (u,k),v in codes.items() if u==i])
    val=Counter()
    for (i,k),v in codes.items():val[clusters[v]]+=s[i]
    order={i:j for j,i in enumerate(sorted(val,key=lambda i:(val[i],i)))}
    sizes=tuple(val[i] for i in order)
    lines=tuple(sorted(set(tuple(sorted(order[clusters[x]] for x in c)) for c in long)))
    return sizes,lines

def freepar(sizes,lines):
    return not free(len(sizes),[xor(1<<j for j in c) for c in lines])[1]

def easy(s,l):
    return any(not any(c.count(i)==1 for c in l) for i in range(len(s)))

@lru_cache(maxsize=9000)
def canonical(s,l,cap=3000):
    def ranks(q):
        idx={z:i for i,z in enumerate(sorted(set(q)))}
        return tuple(idx[z] for z in q)
    m=len(s);old=ranks(s)
    while True:
        lists=[[]for i in s]
        for c in l:
            idx=tuple(sorted(old[i] for i in c))
            for i in c:lists[i].append(idx)
        prior=[(v,tuple(sorted(w))) for v,w in zip(old,lists)]
        now=ranks(prior)
        if now==old:break
        old=now
    groups=[[i for i in range(m) if old[i]==j] for j in range(max(old)+1)]
    def shapes(sets):
        vec=[None]*m
        for g in product(*sets):
            for i,v in enumerate(v for row in g for v in row):vec[v]=i
            yield tuple(sorted(tuple(sorted(vec[j] for j in c)) for c in l))
    if prod(factorial(len(g)) for g in groups)>cap:
        return s,next(shapes([[g] for g in groups]))
    return s,min(shapes([permutations(g) for g in groups]))

def groupby3(ceiling,shapes):
    sts={}
    for sh in shapes:
        for T,s,l,o,poss in generate(sh,ceiling):
            if freepar(s,l):
                print('triple bad',sh,T);raise SystemExit
            state=canonical(s,l)
            if state not in sts:sts[state]=sh
    return sts

def ext3(sts,ceiling,mode,limit=15):
    out={};stat=Counter();offs=Counter()
    for (s,l),hist in sts.items():
        m=len(s)
        stat['in']+=1
        if m>limit:
            stat['large']+=1;offs[m]+=1;continue
        poss=allowed(s,l,2*(ceiling-sum(s)))
        if not poss:continue
        stat['checked']+=1
        for labs in triples(m,poss):
            stat['ext']+=1
            r,t=add_color(s,l,labs)
            if easy(r,t):continue
            if freepar(r,t):
                print('no parity!',r,t,hist,s,l,labs,flush=True)
                raise SystemExit
            if 't'in mode:continue
            stat['surv']+=1
            state=canonical(r,t)
            if state not in out:out[state]=(hist,s,l,labs)
    print(ceiling,dict(stat),'lost',dict(offs),'out',len(out),dict(Counter(len(s) for s,l in out)),flush=True)
    return out

if __name__=='__main__':
    cap=int(sys.argv[1])
    shapes=[sh for sh in combinations_with_replacement(range(3,1+(cap-1)//4),3) if sh[1]<5]
    start=groupby3(cap,shapes)
    print('start',len(start),flush=True)
    for n in range(3,int(sys.argv[2])):
        start=ext3(start,cap<<(n-3),'t' if n+1==int(sys.argv[2]) else '')
