from v4pair import *
def masksum(lst):
    v=0
    for t in lst:v|=t
    return v
def transpose(a,n=0):
    return tuple(sum(1<<i for i,y in enumerate(a) if y>>j&1)for j in range(n or max(a).bit_length()))
def orbits(d):
    if not d:yield ();return
    first=d[0]
    k=d.count(first)
    for before in permutations(range(k)):
        for t in orbits(d[k:]):yield before+tuple(v+k for v in t)
def commonseq(m,n):
    masks=sorted(range(1,1<<n),key=lambda j:(j.bit_count(),j))
    h={q:[x for x in masks if x.bit_count()==q] for q in range(2,n+1)}
    def rec(rows,cols,sum0,old,first):
        r=len(rows)
        if r==m:
            yield rows
            return
        maxlen=min(n,(15-sum0)//(m-r))
        need2=[];need1=[]
        for i,c in enumerate(cols):
            if c.bit_count()==1:need1.append(i)
            elif not c:need2.append(i)
        if sum0+2*len(need2)+len(need1)>15 or (r==m-1 and need2):return
        for q in range(old,maxlen+1):
            for word in h[q]:
                if old==q and word<first:continue
                if any(c==cols[j+1] and word>>j&3==2 for j,c in enumerate(cols[:-1])):continue
                if r==m-1 and any(not word>>i&1 for i in need1):continue
                if r==m-2 and any(not word>>i&1 for i in need2):continue
                nextcols=tuple(c*2+(word>>i&1)for i,c in enumerate(cols))
                yield from rec(rows+(word,),nextcols,sum0+q,q,word)
    yield from rec((),(0,)*n,0,2,0)
@lru_cache(None)
def orbits_l(d):
    return tuple(orbits(d))
def graphs(m,n):
    seen=set()
    for a in commonseq(m,n):
        c=tuple(sorted(transpose(a,n)))
        if c in seen:continue
        d=tuple(w.bit_count()for w in a)
        for perm in orbits_l(d):
            seen.add(tuple(sorted(transpose(tuple(a[j]for j in perm),n))))
        yield a
def blocks(pa):
    b=transpose(pa)
    S={(i,j)for i,x in enumerate(pa)for j in bits(x)}
    out=[]
    while S:
        c={S.pop()};todo=list(c)
        while todo:
            i,j=todo.pop()
            if pa[i].bit_count()==2:
                p=i,(pa[i]^(1<<j)).bit_length()-1
                if p in S:S.remove(p);c.add(p);todo.append(p)
            if b[j].bit_count()==2:
                p=(b[j]^(1<<i)).bit_length()-1,j
                if p in S:S.remove(p);c.add(p);todo.append(p)
        out.append(c)
    return out
def chainreq(pa):
    req=[]
    for c in blocks(pa):
        x=sum(1<<v for v in {i for i,j in c})
        y=sum(1<<v for v in {j for i,j in c})
        if len(c)>=x.bit_count()+y.bit_count():return
        if len(c)>=2:req.append((x,y))
    return req
if __name__=='__main__':
 import time
 for m in range(4,8):
    for n in range(m,8):
        t=time.time()
        g=list(graphs(m,n));print(m,n,len(g),Counter(sum(x.bit_count()for x in a)for a in g if chainreq(a)!=None),round(time.time()-t,3),flush=True)
