from collections import defaultdict, Counter
from itertools import product, permutations, combinations, combinations_with_replacement
from functools import lru_cache
import sys
from small_cube import combos

def bits(x):
    while x:
        v=x&-x;yield v.bit_length()-1;x^=v

def new_state(T):
    n=len(T[0])
    lines=defaultdict(list)
    for k,w in enumerate(T):
        for i in range(n):
            lines[i,w[:i]+w[i+1:]].append(k)
    group=list(range(len(T)))
    for c in lines.values():
        assert len(c)>1
        if len(c)==2:
            x,y=[group[i] for i in c]
            if x!=y:group=[x if j==y else j for j in group]
    c=Counter(group)
    order=sorted(c,key=lambda i:(c[i],i))
    sizes=tuple(c[i] for i in order)
    owner=[order.index(j) for j in group]
    long=tuple(sorted(set(tuple(sorted(owner[i] for i in line)) for line in lines.values() if len(line)>2)))
    return sizes,long,owner

def kernel(A):
    v={}
    for x in A:
        while x:
            i=x.bit_length()-1
            if i not in v:
                v[i]=x;break
            x^=v[i]
    return v

def red(x,v):
    while x and ((i:=x.bit_length()-1) in v):x^=v[i]
    return x

def free(m,eqs):
    v=kernel(eqs)
    h=[0]*m
    j=0
    for i in range(m):
        if i not in v:
            h[i]=1<<j
            j+=1
        else:
            h[i]=xor(h[b] for b in bits(v[i]^(1<<i)))
    return h,j
def xor(items):
    x=0
    for v in items:x^=v
    return x

@lru_cache(maxsize=20000)
def masks_for(m,lines):
    allm=(1<<m)-1
    # Possible disjoint subfamilies need two or more appearances per line.
    b=[]
    for c in lines:
        u={j for j in c}
        b.append((sum(1<<j for j in u),sum(1<<j for j in u if c.count(j)==1)))
    masks=[h for h in range(1,1<<m) if all(not h&t or (h&u).bit_count()!=1 for u,t in b)]
    f,k=free(m,[xor(1<<j for j in c) for c in lines])
    return tuple(masks),f,k

def inc_for(m,lines,nonbox,verbose=False):
    masks,basis,k=masks_for(m,lines)
    if not k:return masks
    allm=(1<<m)-1
    singles=[sum(1<<(m*b) for b in bits(v)) for v in basis]
    live=list(masks)
    while live:
        mat=kernel(z*(h&~nonbox) for h in live for i in bits(allm^h) if (z:=singles[i]))
        if len(mat)==(m-nonbox.bit_count())*k:break
        keep=[h for h in live if all(not red((h&~nonbox)<<(m*i),mat) for i in range(k))]
        if len(keep)==len(live):break
        live=keep
    a=0
    for h in live:a|=h
    return tuple(live) if a==allm else ()

def nb_options(sizes,budget,x=0):
    yield x
    for i in range(x.bit_length(),len(sizes)):
        if sizes[i]>=budget:break
        yield from nb_options(sizes,budget-sizes[i],x|(1<<i))

@lru_cache(maxsize=50000)
def allowed(sizes,lines,budget):
    m=len(sizes)
    allm=(1<<m)-1
    if not all(any(i in c and c.count(i)==1 for c in lines) for i in range(m)):return ()
    # Try maximal nonbox supports only, since removing more boxes weakens the test.
    out=[]
    for h in nb_options(sizes,budget):
        absent=(allm^h)
        if absent and sum(sizes[i] for i in bits(h))+sizes[(absent&-absent).bit_length()-1]<budget:continue
        masks=inc_for(m,lines,h)
        if masks:out.append((h,masks))
    return tuple(out)

def generate(shape,limit):
    for T in combos(*shape,limit=limit-1,skip_bad_pairs=False):
        sz,ls,owners=new_state(T)
        if any(len({(w[i],w[j]) for w in T}) <=7 for i,j in combinations(range(3),2)):continue
        if poss:=allowed(sz,ls,2*(limit-len(T))):
            yield T,sz,ls,owners,poss

def arity3(limit):
    for sh in combinations_with_replacement(range(3,1+(limit-1)//4),3):
        if sh[1]==5:continue
        cases=list(generate(sh,limit))
        print(sh,len(cases),Counter((len(t),len(sz)) for t,sz,l,h,a in cases),flush=True)

if __name__=='__main__':arity3(int(sys.argv[1]))
