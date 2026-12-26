from itertools import combinations
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m^=u
def getfaces(n,k):
    return [sum(1<<j for j in c)for c in combinations(range(n),k)]
def sub(m):
    r=m
    while True:
        yield r
        if r==0:return
        r=(r-1)&m
def generate(n=6):
    top=(1<<n)-1
    faces=getfaces(n,3)
    guards=getfaces(n,4)
    defs=[(i,x)for x in faces+[3]for i in sub(top^x)]
    W=[sum(1<<(i|j)for j in sub(x))for i,x in defs]
    viol=[]
    need=[]
    for t in guards:
        c=sum(1<<x for x in sub(t))
        for w in sub(t):
            viol.append(sum(1<<r for r,(i,x) in enumerate(defs) if i&t&~x==w&~x))
    col=[[sum(1<<j for j,r in enumerate(viol)if r>>f&1)for f in range(len(defs))]][0]
    old=0
    for j in range(len(guards)):
        old|=1<<(j*16)
    def full(open):
        x=open
        for u in [8,4,2,1]:x|=x>>u
        return (x&old)==old
    other=[sum(1<<j for j,c in enumerate(W)if c>>v&1)for v in range(1<<n)]
    # same support gives a shattered 4-set
    share=[sum(1<<j for j,(_,y) in enumerate(defs)if x==y and x!=3 or j==i)for i,(_,x)in enumerate(defs)]
    # P projection on a chosen triple cannot be full
    faces_mask={t:sum(1<<i for i,(_,x)in enumerate(defs)if x==t)for t in faces}
    def enough(p,active):
        if not p:return True
        for f in bits(active):
            m=faces[f]
            if all(p&sum(1<<(t|a)for a in sub(top^m))for t in sub(m)):return False
        return True
    mark=[0 if x==3 else 1<<faces.index(x)for i,x in defs]
    count=0
    def step(can,seen,once,open,act,p,path):
        nonlocal count
        count+=1
        if not once:raise ValueError(path)
        # eliminate options directly blocked by a lone missing value
        cand=None;num=9999
        for v in bits(once):
            u=can&other[v]
            if u.bit_count()<num:
                cand=u;num=u.bit_count()
                if not num:return
        while cand:
            b=cand&-cand
            can^=b;cand^=b
            i=b.bit_length()-1
            q=open&~col[i]
            if not full(q):continue
            pp=p if mark[i]else p|W[i]
            if not enough(pp,act|mark[i]):continue
            step(can&~share[i],seen|W[i],(once&~W[i])|(W[i]&~seen),q,act|mark[i],pp,path+[i])
            if count>=500000:raise TimeoutError
    for k in (2,1,0):
        i=defs.index((0,(1<<k)-1|((1<<(3-k))-1)<<2))
        can=sum(1<<j for j,(_,t)in enumerate(defs)if (t&3).bit_count()>=k)
        count=0
        try:step(can&~share[i],W[i],W[i],((1<<len(viol))-1)&~col[i],mark[i],0,[i])
        except TimeoutError:pass
        print(k,count,flush=True)
if __name__=='__main__':generate()

