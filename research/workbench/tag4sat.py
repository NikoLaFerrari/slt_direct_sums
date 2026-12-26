from five_bit_search import *
from math import comb
from functools import reduce
from itertools import chain
import sys
def capat(form,arr,r):
 arr=list(arr)
 if r<0:form.add()
 else:bound(form,arr,r)
def build(path,b=4,kinds='TTT',minact=4,u=None,tcap=None,vmax=None,dmax=None,wmax=None,mc=None,tc=None,anchor=0,sym=True,extra=None):
 f=Formula();add=f.add
 shapes=[4 if k in 'QU' else 3 for k in kinds];axes=tuple(range(len(kinds)));bits=tuple(range(b));W=range(1<<b)
 @lru_cache(None)
 def letters(ids):
    return tuple(product(*(range(shapes[i]) for i in ids)))
 P=letters(axes)
 row={(h,w):f.var() for w in W for h in P}
 @lru_cache(None)
 def OR(ls):
    if len(ls)==1:return ls[0]
    v=f.var();add(-v,*ls)
    for x in ls:add(v,-x)
    return v
 def some(xs):return OR(tuple(xs))
 def allof(xs):return -some(-x for x in xs)
 def at_least(v,xs,n):
    for z in combinations(xs,max(0,len(xs)-n+1)):add(-v,*z)
 @lru_cache(None)
 def union(ids,h,w):
    return some(row[g,w] for g in P if projection(g,ids)==h)
 @lru_cache(None)
 def full(ids,h,G):
    z=sum(1<<i for i in G)
    return allof(some(union(ids,h,w) for w in W if w&z==x) for x in W if not(x&~z))
 @lru_cache(None)
 def level(lst):
    return tuple(some(allof(part) for part in combinations(lst,k)) for k in range(2,len(lst)+1))
 @lru_cache(None)
 def mix(ids,h,k,a):
    assert a not in ids
    return tuple(full(ids,h,G) for G in combinations(bits,k))+tuple(v for G in combinations(bits,k-1) for v in level(tuple(full(ids+(a,),h+(s,),G) for s in range(shapes[a]))))
 add(*row.values())
 for h in P:
    for w in W:
        v=row[h,w]
        bs=[row[h,w^1<<i] for i in bits]
        ts=[]
        for i,k in enumerate(kinds):
            a=some(row[h[:i]+(s,)+h[i+1:],w] for s in range(shapes[i]) if s!=h[i])
            if k in 'PQ' or (k=='T' and h[i]<2):add(-v,a)
            ts.append(a)
        at_least(v,bs+ts,minact)
        at_least(v,bs,minact-len(axes))
 for w in W:
    v=union((),(),w)
    if u is not None:add(v if (u>>w)&1 else -v)
    if len(axes)==3 and minact>=4:at_least(v,[union((),(),w^1<<i) for i in bits],2)
 for g in combinations(bits,4):add(-full((),(),g))
 if tcap is not None:capat(f,[full((),(),g) for g in combinations(bits,3)],tcap)
 for i in axes:
    for g in combinations(bits,3):
        for a,c in combinations(range(shapes[i]),2):add(-full((i,),(a,),g),-full((i,),(c,),g))
 for ids in combinations(axes,2):
    boxes=cycles([shapes[i] for i in ids])
    for g in combinations(bits,2):
        vs={h:full(ids,h,g) for h in letters(ids)}
        for box in boxes:add(*(-vs[h] for h in box))
 for ids in combinations(axes,3):
    for g in combinations(bits,1):
        vs={h:full(ids,h,g) for h in letters(ids)}
        if all(shapes[i]==3 for i in ids):
            for box in ternary_prisms((3,3,3)):add(*(-vs[h] for h in box))
        else:forbid_pseudocube(f,vs,False)
    for g in combinations(bits,2):
        capat(f,[full(ids,h,g) for h in letters(ids)],sum(shapes[i] for i in ids)-2)
 if len(axes)==4:forbid_pseudocube(f,{h:some(row[h,w] for w in W) for h in P},False)
 def vals(ids):return [full(ids,h,g) for h in letters(ids) for g in combinations(bits,2)]
 if vmax is not None:capat(f,chain.from_iterable(vals(ids) for ids in combinations(axes,2)),vmax)
 if dmax is not None:capat(f,chain.from_iterable(vals((i,)) for i in axes),dmax)
 if wmax is not None:capat(f,vals(axes),wmax)
 if tc is not None:capat(f,mix((),(),3,anchor),tc)
 if mc is not None:
    K=tuple(i for i in axes if i!=anchor)
    capat(f,chain.from_iterable(mix(K,h,2,anchor) for h in letters(K)),mc)
 if extra:extra(f,row,union,full,mix,letters,level)
 if sym:
    def lex(fn):
        lex_max(f,((v,row[fn(h,w)]) for (h,w),v in row.items()),100)
    for i,k in enumerate(kinds):
        for p,q in combinations(range(2 if k=='T' else shapes[i]),2):
            lex(lambda h,w:(h[:i]+(q if h[i]==p else p if h[i]==q else h[i],)+h[i+1:],w))
    for i,j in combinations(axes,2):
        if kinds[i]!=kinds[j] or ((mc is not None or tc is not None) and anchor in (i,j)):continue
        def trans(h,w):
            k=list(h);k[i],k[j]=k[j],k[i];return tuple(k),w
        lex(trans)
    if u is None:
        for i in bits:lex(lambda h,w:(h,w^1<<i))
        for i,j in combinations(bits,2):lex(lambda h,w:(h,w^((1<<i)|(1<<j)) if (w>>i^w>>j)&1 else w))
 f.write(path);return f.variables,f.clauses
if __name__=='__main__':print(build(sys.argv[1],int(sys.argv[2]),sys.argv[3],tcap=int(sys.argv[4])))
