from cpdfs import bits,sub,getfaces
from functools import lru_cache,reduce
import operator
def search(n):
    top=(1<<n)-1
    faces=getfaces(n,3)
    guards=getfaces(n,4)
    defs=[(i,x)for x in faces+[3]for i in sub(top^x)]
    W=[sum(1<<(i|j)for j in sub(x))for i,x in defs]
    viol=[]
    for t in guards:
        for w in sub(t):
            viol.append(sum(1<<r for r,(i,x) in enumerate(defs) if i&t&~x==w&~x))
    col=[sum(1<<j for j,r in enumerate(viol)if r>>f&1)for f in range(len(defs))]
    other=[sum(1<<j for j,c in enumerate(W)if c>>v&1)for v in range(1<<n)]
    share=[sum(1<<j for j,(_,y) in enumerate(defs)if x==y and x!=3 or j==i)for i,(_,x)in enumerate(defs)]
    mark=[0 if x==3 else 1<<faces.index(x)for i,x in defs]
    size=len(faces)*(1<<(n-3))
    opts=[sum(1<<i for i,(y,v) in enumerate(defs)if v==x)for x in faces]
    forbid=[[sum(1<<i for i,(a,b)in enumerate(defs[size:])if (a&x)==t)for t in sub(x&~3)]for x in faces]
    @lru_cache(None)
    def marks(P):
        j=bad=0;single=[]
        for i,row in enumerate(forbid):
            miss=[v for v in row if not v&P]
            if not miss:
                j|=1<<i;bad|=opts[i]
            single.append(miss[0]<<size if len(miss)==1 else 0)
        return j,bad,single
    @lru_cache(None)
    def prune(j,b):
        return reduce(operator.and_,(viol[16*j+x] for x in bits(b)))
    count=0
    def step(can,seen,once,open,act,p):
        nonlocal count
        count+=1
        if not once:raise ValueError()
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
            a=act|mark[i]
            pp=p if mark[i]else p|(1<<(i-size))
            j,bad,single=marks(pp)
            if j&a:continue
            bad|=share[i]
            for t in bits(a):bad|=single[t]
            for j in range(len(guards)):
                o=(q>>(16*j))&65535
                assert o
                bad|=prune(j,o)
            step(can&~bad,seen|W[i],(once&~W[i])|(W[i]&~seen),q,a,pp)
            if count>=20000000:raise TimeoutError
    for k in (2,1,0):
        i=defs.index((0,(1<<k)-1|((1<<(3-k))-1)<<2))
        can=sum(1<<j for j,(_,t)in enumerate(defs)if (t&3).bit_count()>=k)
        count=0
        try:step(can&~share[i],W[i],W[i],((1<<len(viol))-1)&~col[i],mark[i],0)
        except TimeoutError:pass
        print(k,count,marks.cache_info(),prune.cache_info(),flush=True)
if __name__=='__main__':search(6)

