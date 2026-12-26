from itertools import product,combinations,permutations
from collections import Counter,defaultdict
from box_parity import SPACES,LAYERS
from pure_support import EVEN
from search_ds import core
# xyz, reference 2
WORDS=list(product(range(3),repeat=3))
HIGH=[i for i,w in enumerate(WORDS) if 2 not in w]
def wordmask(m):
    return [w for i,w in enumerate(WORDS) if m>>i&1]
def index(m):
    return sum((m>>idx&1)<<j for j,idx in enumerate(HIGH))
def spaces():
    zz=[0]
    for i in HIGH:
        w=WORDS[i];basis=sum(1<<j for j,q in enumerate(WORDS) if all(y in (x,2) for x,y in zip(w,q)))
        zz += [v^basis for v in zz]
    return zz[1:]
def allcubes():
    layers=(0,)+LAYERS
    for a,b,c in product(layers,repeat=3):
        if not (a|b|c) or ((a^b^c)&~(a&b&c)):continue
        yield a|b<<9|c<<18

def pairs_same():
    by=defaultdict(list)
    masks=spaces()
    for m in allcubes():by[index(m)].append(m)
    stats=Counter()
    supports=defaultdict(list)
    checks=0
    for h,vs in by.items():
        minimal=[m for m in vs if not any(n&m==n for n in vs if n!=m)]
        ok=0
        for a,b in combinations(minimal,2):
            checks+=1
            if any(z&(a&b)==z for z in masks):continue
            supports[h].append((a,b)); ok+=1
        stats[(h.bit_count(),len(minimal),bool(ok))]+=1
    print(len(by),len(supports),stats,checks,sum(map(len,supports.values())))
    return supports
if __name__=='__main__':pairs_same()
def shadows(m):
 return tuple(sum(1<<j for j in {3*w[x]+w[y] for w in wordmask(m)}) for x,y in combinations(range(3),2))
def diag(a,b):
 z=[sum((e&x&y)==e for e in EVEN[1:]) for x,y in zip(shadows(a),shadows(b))]
 return tuple(sorted(x.bit_length() for x in z))
