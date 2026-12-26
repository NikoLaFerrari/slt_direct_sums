from cube_private import *
def build(n,d,stem,minimum=False,maxd=None,assume=0,cap=6):
    b=3
    f=Formula();allm=(1<<n)-1
    verts=range(1<<n)
    fixed=3
    active={m:f.var() for m in faceid(n,b)}
    faces={(m,w):f.var()for m in active for w in sub(m^allm)}
    low={w:f.var()for w in sub(fixed^allm)}
    miss={m:{v:f.var()for v in sub(m)}for m in faceid(n,b+1)}
    pick=((1<<d)-1)|(((1<<(b-d))-1)<<2)
    if maxd is None:maxd=2
    f.add(faces[pick,0])
    for m in active:
        allvals=[]
        if not (d<=(m&fixed).bit_count()<=maxd):f.add(-active[m])
        for w in sub(m^allm):
            v=faces[m,w]
            allvals.append(v)
            f.add(-v,active[m])
            for t,arr in miss.items():
                for z in sub(m&t):f.add(-v,-arr[z|(w&t)])
        f.add(-active[m],*allvals)
        for v1,v2 in combinations(allvals,2):f.add(-v1,-v2)
    for arr in miss.values():f.add(*arr.values())
    for w in verts:
        current=[faces[m,w&~m]for m in active]
        p=low[w&~fixed]
        f.add(-p,*current)
        for i,v in enumerate(current):
            f.add(-v,p,*current[:i],*current[i+1:])
    for w,p in low.items():
        for t,arr in miss.items():
            for z in sub(fixed&t):f.add(-p,-arr[z|(w&t)])
    for m in active:
        choices=[]
        for z in sub(m&~fixed):
            v=f.var()
            choices.append(v)
            for t in sub(allm&~(m|fixed)):f.add(-v,-low[z|t])
        f.add(-active[m],*choices)
    if assume:f.add(*low.values())
    for m in faceid(n,2):
        if m&fixed:continue
        vs=[]
        for z in sub(m):
            v=f.var()
            vs.append(v)
            for t in sub(allm&~(m|fixed)):f.add(-v,-low[z|t])
        f.add(*vs)
    from rank_budget import bound
    bound(f,list(active.values()),cap)
    f.write(stem+'.cnf')
    return faces,low
def trial(n,d,maxd,limit,proof=False):
    stem=f'cpmax-{n}-{d}-{maxd}'
    f,l=build(n,d,stem,maxd=maxd)
    st=run(stem,limit,proof)
    if st==10:
        val={int(x)for line in open(stem+'.log')if line.startswith('v ')for x in line.split()[1:]if int(x)>0}
        print([(a,b)for(a,b),i in f.items()if i in val], [k for k,i in l.items()if i in val])
if __name__=='__main__':
    for d in [1,0]:
        trial(7,d,2,12,False)

