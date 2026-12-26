from ternary_motif import *
from functools import lru_cache
zs=spaces()
@lru_cache(None)
def dc(m):
    return sum(1 for z in zs if m&z==z).bit_length()
def shares(a,b):
    return any(z&(a&b)==z for z in zs)
def paths():
    ps=pairs_same()
    from collections import Counter
    counts=Counter()
    for h,v in ps.items():
        edges={(a,b) for pair in v for a,b in permutations(pair)}
        for a,b in edges:
            for d,c in edges:
                if d!=b or c==a or shares(a,b|c) or shares(c,a|b):continue
                if dc(a|b)>3 or dc(b|c)>3:continue
                if dc(a|b)+dc(c)>5 or dc(b|c)+dc(a)>5: continue
                counts[(dc(a|b),dc(b|c),h.bit_count())]+=1
                yield a,b,c
    print(counts)
if __name__=='__main__':
    xs=list(paths())
    print(len(xs))
