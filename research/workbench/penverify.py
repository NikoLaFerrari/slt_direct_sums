from penstates import *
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
    def fill():
        for j in I:
            if sum((s>>j)&1 for s in vals)!=1:continue
            for b,(m,v) in enumerate(p):
                if not (m|v)>>j&1 or b in must or vals[b]>>j&1:continue
                vals[b]|=1<<j
                yield from fill()
                vals[b]^=1<<j
            return
        for b,(m,v) in enumerate(p):
            if b in must:continue
            for i in bits(m&vals[b]):
                if vals[b]&~xbits[i]:continue
                old=vals[b]
                vals[b]=xbits[i]
                must[b]=i
                yield from fill()
                del must[b]
                vals[b]=old
            # branch if m first, also allow normal at this and later rows
            if vals[b]&~v:return
            must[b]=-1
            yield from fill()
            del must[b]
            return
        yield tuple(features[must[b]] if must[b]>=0 else sum(mask[i] for i in bits(vals[b])) for b in range(n))
    if n==0:return []
    # Pre-deciding an empty b as normal would later deny introducing
    # a tip there to support another exception. Branch only at a forced b.
    def rec():
        for j in I:
            if sum((s>>j)&1 for s in vals)!=1:continue
            for b,(m,v) in enumerate(p):
                if b in must and must[b]>=0:continue
                if not ((v if b in must else m|v)>>j&1) or vals[b]>>j&1:continue
                vals[b]|=1<<j
                yield from rec()
                vals[b]^=1<<j
            return
        for b,(m,v) in enumerate(p):
            if b in must or not vals[b]:continue
            for i in bits(m&vals[b]):
                if vals[b]&~xbits[i]:continue
                old=vals[b]
                vals[b]=xbits[i]
                must[b]=i
                yield from rec()
                del must[b]
                vals[b]=old
            if vals[b]&~v:return
            must[b]=-1
            yield from rec()
            del must[b]
            return
        yield tuple(features[must[b]] if must.get(b,-1)>=0 else sum(mask[i] for i in bits(vals[b])) for b in range(n))
    # A row classified as normal may need an exceptional layer whose
    # original required tips exclude the exceptional index. In that case
    # the normal branch is sufficient for its initial charge. But it could
    # later have to host the exceptional index itself. Allow that possibility
    # by fixing choices separately per configuration instead.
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
if __name__=='__main__':
 for P in [(0,0,0,0,1),(0,0,1,0,2)]:
    z=sorted(set(genred(P)))
    print('checking',P,len(z))
    alive=0
    for p in z:
        o=works(p,P)
        if o:
            alive+=1
            if alive<5:print(p,o)
    print('surviving',alive)
