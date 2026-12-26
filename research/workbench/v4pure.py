from v4apply import *
def split(T):
    p=blocks(T)
    sizes=tuple(map(len,p));long=long_lines(p)
    return p,tuple(layers(sizes,long))
def puretest(T,tab,s,verbose=False):
    p,hs=split(T)
    m=len(p)
    full=(1<<m)-1
    def get_f(h):
        return mapped((t for j in bits(h) for t in p[j]),tab,s)
    # degree condition at each pure F row: in selected mixed positions
    n=len(tab)
    k=2 # for mix=3
    if min(degree(get_f(full)).values())<k:return 1
    vals={}
    def fast_degree(F):
        d=defaultdict(int)
        for f in F:
            for i in range(n):
                d[f[:i]+('!',)+f[i+1:]]+=1
        return all(sum(d[f[:i]+('!',)+f[i+1:]]>1 for i in range(n))>=k for f in F)
    H=[h for h in hs if fast_degree(get_f(h))]
    if verbose:print([len(hs),len(H)],m)
    if reduce(or_,H,0)!=full:return 2
    for i,j in combinations(range(n),k):
        F={}
        for u,b in enumerate(p):
            F[u]=set((tab[i][s][x[i]],tab[j][s][x[j]])for x in b)
        # Each candidate occurrence (block,edge) can move at each pure position.
        # Prune whenever some allowed h containing that block has no neighbor at relevant axis
        while True:
            change=False
            for h in H:
                if not any(F[u]for u in bits(h)):continue
                g=core(tuple(set.union(*(F[u]for u in bits(h)))))
                for u in bits(h):
                    if any(x not in g for x in F[u]):
                        F[u].intersection_update(g)
                        change=True
            if not change:break
        if any(F.values()):return 3
    return 0
if __name__=='__main__':
    tt=tables()
    cc=Counter()
    for i,(w,T,_)in enumerate(data('uniq.dat')):
        for tab in tt[i][::1]:
            if tab[0][0]>tab[0][1]:continue
            u=puretest(T,tab,0)
            v=puretest(T,tab,1) if not u else 0
            cc[w,bool(u+v),max(u,v)]+=1
    print(cc)

