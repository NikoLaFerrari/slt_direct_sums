from functools import lru_cache
from collections import Counter,defaultdict
from itertools import product,combinations,permutations
def partitions(n, prefix=()):
    if len(prefix)==n:
        if len(set(prefix))<n and not(len(set(prefix))==2 and max(prefix.count(r) for r in set(prefix))==n-1):yield prefix
        return
    for v in range(max(prefix,default=-1)+2):
        yield from partitions(n,prefix+(v,))
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b
def masks(a):
    return [sum(1<<j for j,t in enumerate(a) if v==t) for v in sorted(set(a))]
def coverage(a,b,p):
    return [u|v for u in a if not u>>p&1 for v in b if not v>>p&1]
@lru_cache(None)
def tables(q):
    full=(1<<q)-1
    par=[(t,masks(t))for t in partitions(q)]
    lst=[]
    for (a,A),(b,B) in product(par,repeat=2):
        if any((u&v).bit_count()>1 for u in A for v in B):continue
        k=sum(any((c|1<<p)==full for c in coverage(A,B,p))for p in range(q))
        if q+2*k<8:lst.append((a,b,k))
    return lst
if __name__=='__main__':
 for q in range(4,8):
    tab=tables(q)
    print(q,len(tab),Counter((len(set(a)),len(set(b)),k) for a,b,k in tab),flush=True)

