"""Classify parity exceptions of ordinary pseudocubes in [3] x [3] x [q]."""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from pure_support import LINES, EVEN

LAYERS = tuple(m for m in range(1,512) if all((m&line).bit_count()!=1 for line in LINES))
SPACES = {m:tuple(z for z in EVEN if m&z==z) for m in LAYERS}


def exceptional(layers):
    union = repeated = 0
    for m in layers:
        repeated |= union&m
        union |= m
    if union!=repeated:
        return False
    if sum(len(SPACES[m]).bit_length()-1 for m in layers)>4:
        return False
    span={0}
    for m in layers:
        if any(z in span for z in SPACES[m] if z):
            return False
        span={x^y for x in span for y in SPACES[m]}
    return True


def routes(q):
    maps=[]
    for p in permutations(range(3)):
        for t in permutations(range(3)):
            for tr in (False,True):
                perm=[3*t[y]+p[x] if tr else 3*p[x]+t[y] for x in range(3) for y in range(3)]
                maps.append({m:sum(1<<perm[j] for j in range(9) if m>>j&1) for m in LAYERS})
    counter=Counter()
    for layers in combinations_with_replacement(LAYERS,q):
        if exceptional(layers):
            key=min(tuple(sorted(f[m] for m in layers)) for f in maps)
            counter[key]+=1
    return counter

if __name__=="__main__":
    for q in range(2,5):
        orbits=routes(q)
        print(q, len(orbits),sum(orbits.values()),list(orbits.items()),flush=True)
