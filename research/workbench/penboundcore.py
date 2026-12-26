from pentagon import *
def genred(p,weight):
    groups=profile(p)
    same=code(p[i-1]==p[(i+1)%5] for i in I)
    D=[2]*5+[2*int(same>>i&1) for i in I]
    def make(g):
        vals=[]
        block=code((g>>((i-1)%5)&1) and (g>>((i+1)%5)&1) for i in I)
        for (m,b),c in cost.items():
            if g&~m:continue
            val=tuple([(m|b)>>i&1 for i in I]+[0 if block>>i&1 or not same>>i&1 else 2 if (m>>i)&1 else (b>>i&1) for i in I])
            vals.append((c,val,m,b))
        return sorted(vals)
    tables=[make(g) for g in groups]+[make(0)]
    @lru_cache(None)
    def mincost(k,d):
        if k==len(groups) and not any(d):return 0
        best=100
        for c,v,m,b in tables[k]:
            if c>=best:break
            e=tuple(max(0,x-y) for x,y in zip(d,v))
            if k==len(groups) and e==d:continue
            h=mincost(min(k+1,len(groups)),e)
            best=min(best,h+c)
        return best
    def rec(k,d,ac,low):
        if k==len(groups) and not any(d):yield ()
        for idx,(c,v,m,b) in enumerate(tables[k]):
            if idx<low or c>ac:continue
            e=tuple(max(0,x-y) for x,y in zip(d,v))
            if mincost(min(k+1,len(groups)),e)>ac-c:continue
            for r in rec(min(k+1,len(groups)),e,ac-c,idx if k==len(groups) else 0):
                yield ((m,b),)+r
    yield from rec(0,tuple(D),weight,0)
features=[profile_x for profile_x in [__import__('ubits').profile(z) for z in X]]
xbits=[code(z>>t&1 for t in tips) for z in X]
def colset(p,grp):
    n=len(p)
    must={b:i for b,i in grp}
    vals=[0]*n
    for b,i in grp:vals[b]=xbits[i]
    for i in I:
        rows=[b for b,(m,v) in enumerate(p) if (m|v)>>i&1 and (b not in must or vals[b]>>i&1)]
        if sum((s>>i)&1 for s in vals)!=1:continue
        if len(rows)<2:return []
        if len(rows)==2:
            for b in rows:vals[b]|=1<<i
    def static():
        opts=[]
        for b,(m,v) in enumerate(p):
            if b in must:opts.append([must[b]])
            else:opts.append([-1,*bits(m)])
        for ks in product(*opts):
            present=[xbits[i] if i>=0 else 0 for i in ks]
            val=[features[i] if i>=0 else 0 for i in ks]
            todo=[]
            for j in I:
                if sum((s>>j)&1 for s in present)!=1:continue
                cand=[b for b,(_,v) in enumerate(p) if ks[b]<0 and v>>j&1]
                todo.append([(b,mask[j]) for b in cand])
            for combo in product(*todo):
                vs=val.copy()
                for b,t in combo:vs[b]|=t
                yield tuple(vs)
    # Delete dominated restrictions.
    out=[]
    for xs in sorted(set(static()),key=lambda t:sum(v.bit_count() for v in t)):
        if not any(all(not x&~y for x,y in zip(prev,xs)) for prev in out):
            out.append(xs)
    return out
def works(p,P):
 slots=[(P[i],i) for i in I]
 for i in I:
    if not p[P[i]][1]>>i&1:slots.append((P[i],i))
 @lru_cache(None)
 def patterns(grp):return colset(p,grp)
 def cand(cols):
    if not cols:return False
    zz=sorted([patterns(tuple(x)) for x in cols],key=len)
    if not zz[0]:return False
    def search(sofar,k):
        if k==len(zz):return sofar
        for val in zz[k]:
            if any(sum((v&w) for v,w in zip(x,val))<0 for x in sofar):raise AssertionError
            okay=True
            for prev in sofar:
                seen=0
                for a,b in zip(prev,val):
                    if seen&a&b:okay=False;break
                    seen|=a&b
                if not okay:break
            if okay:
                out=search(sofar+[val],k+1)
                if out:return out
        return False
    return search([],0)
 def rec(i,cols):
    if i==len(slots):
        ans=cand(cols)
        if ans:return tuple(tuple(g) for g in cols),ans
        return False
    a,b=slots[i]
    for g in cols:
        if any(m==a for m,v in g):continue
        g.append((a,b))
        out=rec(i+1,cols)
        g.pop()
        if out:return out
    return rec(i+1,cols+[[(a,b)]])
 return rec(0,[])
