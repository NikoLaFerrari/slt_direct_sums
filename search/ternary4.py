"""Small connected even certificates in a four-ternary subbox."""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations

WORDS=tuple(product(range(3),repeat=4))
@lru_cache(None)
def ternary4(limit):
    vectors=[0]
    for corner in product(range(2),repeat=4):
        base=sum(1<<j for j,w in enumerate(WORDS) if all(x in (c,2) for x,c in zip(w,corner)))
        vectors += [v^base for v in vectors]
    neighbors=[sum(1<<k for k,t in enumerate(WORDS) if sum(a!=b for a,b in zip(w,t))==1)
               for w in WORDS]
    result=[]
    for mask in vectors[1:]:
        if mask.bit_count()>limit:
            continue
        visited=0
        pending=mask&-mask
        while pending:
            bit=pending&-pending
            visited|=bit
            pending=(pending|neighbors[bit.bit_length()-1])&mask&~visited
        if visited==mask:
            result.append(tuple(i for i in range(len(WORDS)) if mask>>i&1))
    return result

def add_circuits(form,sizes,lookup,limit):
    if min(sizes)<3:
        return
    for sub in product(*(combinations(range(size),3) for size in sizes)):
        indicators=[lookup.get(tuple(sub[i][v] for i,v in enumerate(w))) for w in WORDS]
        for pattern in ternary4(limit):
            lits=[indicators[j] for j in pattern]
            if None not in lits:
                form.add(*(-v for v in set(lits)))

if __name__=="__main__":
    print(Counter(map(len,ternary4(81))))
