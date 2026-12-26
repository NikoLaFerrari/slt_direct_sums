from v4sig import *
from itertools import combinations
def canonicalpr(T,x,y,z):
    a,b,c=sets=[[0]*(max(t[i]for t in T)+1)for i in [x,y,z]]
    for t in T:a[t[x]]|=1<<t[y]
    def order():
        for p in permutations(range(len(b))):
            d=[sum(1<<p[j]for j in bits(u)) for u in a]
            yield tuple(sorted(d)),p,d
    best=min(v[0]for v in order())
    def perms():
        for d,p,v in order():
            if d!=best:continue
            groups=[[i for i,k in enumerate(v)if k==r]for r in sorted(set(v))]
            for pieces in product(*(permutations(a)for a in groups)):
                h=sum(pieces,())
                yield tuple(h.index(k)for k in range(len(h))),p
    return (len(a),len(b),best),perms()
def layer_types():
    types=defaultdict(set)
    for w,T,_ in data('uniq.dat'):
        for i,j,k in permutations(range(3)):
            sig,vals=canonicalpr(T,i,j,k)
            for a,b in vals:
                g=[0]*w[k]
                for t in T:g[t[k]]|=1<<(a[t[i]]*len(b)+b[t[j]])
                types[sig,w[k]].add(tuple(sorted(g)))
    return types
@lru_cache(None)
def subtypes(sig,k):
    whole=ty[sig,k]
    subs=[set()for _ in range(k+1)]
    for x in whole:
        for i in range(1,k+1):
            subs[i].update(combinations(x,i))
    return subs
def grow(T,k):
    parts=blocks(T)
    m=len(parts)
    sizes=tuple(map(len,parts))
    full=(1<<m)-1
    old=[]
    for i,j in combinations(range(3),2):
        sig,vals=canonicalpr(T,i,j,3-i-j)
        targets=subtypes(sig,k)
        if not targets[k]:return
        a,b=next(vals)
        columns=[reduce(or_,(1<<(a[t[i]]*len(b)+b[t[j]]) for t in p))for p in parts]
        old.append((targets,columns))
    cands=[]
    for h,size in layers(sizes,long_lines(parts)).items():
        if size+8*(k-1)>=64:continue
        pats=tuple(reduce(or_,(c[i]for i in bits(h)))for _,c in old)
        if all((t,) in s[1] for t,(s,c) in zip(pats,old)):cands.append((size,h,pats))
    cands.sort()
    calls=Counter()
    def pick(at,prefix,missing,once,cost,pats):
        left=k-len(prefix)
        if not left:
            yield tuple(t+(j,)for j,s in enumerate(prefix)for i in bits(s) for t in parts[i])
            return
        need=full^ (full^once) if left==1 else missing if left==2 else 0
        for p in range(at,len(cands)):
            size,h,loc=cands[p]
            if cost+left*size>=64:break
            if need&~h:continue
            pn=[]
            for pat,(s,c),t in zip(pats,old,loc):
                v=tuple(sorted(pat+(t,)))
                if v not in s[len(v)]:break
                pn.append(v)
            else:
                calls[len(prefix)+1]+=1
                yield from pick(p,prefix+[h],missing&~h,(once&~h)|(missing&h),cost+size,pn)
    yield from pick(0,[],full,0,0,[(),(),()])
    if calls[k]:print(' ',len(cands),k,calls,flush=True)
if __name__=='__main__':
    ty=layer_types()
    print(len(ty),sum(len(h)for h in ty.values()),flush=True)
    total=Counter()
    with open('v4four.dat','wb')as out:
        for i,(w,T,_)in enumerate(data('uniq.dat')):
            if i%10==0:print('@',i,flush=True)
            for k in range(4,7):
                for v in grow(T,k):
                    total[w,k,len(v)]+=1
                    m,n,z=w
                    array('H',[*w,k,len(v)]+[a+m*(b+n*(c+d*z))for a,b,c,d in v]).tofile(out)
    print(total)

