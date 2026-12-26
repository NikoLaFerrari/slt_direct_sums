from array import array
import sys
sys.path.insert(0,'project/search')
from parity_spectrum import *
from operator import or_
from functools import reduce
from itertools import groupby
def data(name='tpass.dat'):
    t=array('H',open(name,'rb').read())
    i=0
    while i<len(t):
        m,n,k,s=t[i:i+4]
        yield (m,n,k),tuple((v%m,v//m%n,v//m//n)for v in t[i+4:i+4+s]),t[i:i+4+s]
        i+=4+s
def signature(T):
    p=blocks(T)
    m=len(p)
    ll=long_lines(p)
    # simple canonical ordering using residuals
    color=list(map(len,p))
    for j in range(5):
        seq=[(color[i],tuple(sorted(tuple(sorted(color[x]for x in l))for l in ll for t in l if t==i)))for i in range(m)]
        vals=sorted(set(seq))
        color=[vals.index(a)for a in seq]
    ip=sorted(range(m),key=color.__getitem__)
    mp=[ip.index(i)for i in range(m)]
    return tuple(len(p[i])for i in ip), tuple(sorted(tuple(sorted(mp[i]for i in l))for l in ll))
def lift(size,long,boxes,hs):
    m=len(size)
    full=(1<<m)-1
    def rows():
        for l in long:
            w=sum(1<<(j*m)for j in bits(equation(l)))
            for j in bits(boxes):yield w<<j
        for h in hs:
            for i in bits(full^h):yield (h&boxes)<<(i*m)
    basis=echelon(rows())
    if len(basis)==m*boxes.bit_count():return hs
    return tuple(h for h in hs if all(not reduce_row((h&boxes)<<(i*m),basis)for i in bits(h)))
def survive(size,long,boxes,h):
    m=len(size);full=(1<<m)-1
    while True:
        orig=h
        # inclusion into a box forces equality
        cover=0
        incl=[full]*m
        for a in h:
            cover|=a
            for i in bits(a):incl[i]&=a
        if cover!=full:return
        if any((incl[i]&boxes) for i in bits(full^boxes)):return
        for i in range(m):
            if all(sum(1 for j in l if incl[i]>>j&1)!=1 for l in long):return
        eq=[(i,r&boxes)for i,r in enumerate(incl) if (r&boxes).bit_count()>=2]
        if eq:h=tuple(a for a in h if all(a>>i&1 or not a&r for i,r in eq))
        h=lift(size,long,boxes,h)
        if h==orig:return h
@lru_cache(None)
def run(size,long):
    m=len(size)
    full=(1<<m)-1
    hs=tuple(layers(size,long))
    budget=64-2*sum(size)
    for nonbox in cheap_subsets(size,budget):
        s=survive(size,long,full^nonbox,hs)
        if s:return nonbox,len(s)
if __name__=='__main__':
    d=Counter()
    cc=Counter()
    with open('upass.dat','wb')as out:
        for i,(w,T,raw)in enumerate(data()):
            size,long=signature(T)
            sol=run(size,long)
            if sol:
                d[sum(size),len(size)]+=1
                cc[size]+=1
                raw.tofile(out)
            if i%1000==0:print(i,run.cache_info(),sum(d.values()),flush=True)
    print(sorted(d.items()),len(cc))
    print(cc.most_common(45))

