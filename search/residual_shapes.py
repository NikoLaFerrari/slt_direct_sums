"""Enumerate supports after fixing two pure ternary and one injective quaternary axis."""
from itertools import product, permutations, combinations
from functools import lru_cache


@lru_cache(None)
def candidate_layers(a,b):
    # For any row in a fixed slice, deleting its only neighbor (if it had
    # one) would leave no internal move and at most one external direction.
    points=list(product(range(a),range(b)))
    neighbors=[sum(1<<j for j,y in enumerate(points) if sum(i!=k for i,k in zip(x,y))==1)
               for x in points]
    return [s for s in range(1,1<<(a*b)) if s.bit_count()>=3 and
            all((s&m).bit_count()>=2 for i,m in enumerate(neighbors) if s>>i&1)]


def enumerate_support(shape,limit=12):
    a,b,c=shape
    words=list(product(range(a),range(b),range(c)))
    lines=[[sum(1<<j for j,v in enumerate(words) if all(u[k]==v[k] for k in range(3) if k!=i)
                and u[i]!=v[i]) for i in range(3)] for u in words]
    layers=candidate_layers(b,c)
    actions=[]
    for order in permutations(range(3)):
        if tuple(shape[i] for i in order)!=shape:continue
        for perm in product(*(permutations(range(n)) for n in shape)):
            actions.append([words.index(tuple(perm[j][w[i]] for j,i in enumerate(order))) for w in words])
    def canonical(indices):
        return min(sum(1<<perm[j] for j in indices) for perm in actions)
    patterns={}
    for ss in product(layers,repeat=a):
        n=sum(s.bit_count() for s in ss)
        if n>limit:continue
        mask=sum(s<<(i*b*c) for i,s in enumerate(ss))
        indices=[i for i in range(len(words)) if mask>>i&1]
        if any(len({words[i][k] for i in indices})!=shape[k] for k in range(3)):continue
        # Losing one tuple can destroy at most one active direction. A row
        # with just two directions needs two alternative neighbors in both.
        ok=True
        for i in indices:
            moves=[(m&mask).bit_count() for m in lines[i]]
            if sum(v>0 for v in moves)<3 and sum(v>=2 for v in moves)<2:
                ok=False
                break
        if ok and mask not in patterns:
            key=canonical(indices)
            patterns[mask]=key
    return patterns


if __name__=="__main__":
    from collections import Counter
    for shape in [(3,2,2),(3,3,2),(3,3,3)]:
        result=enumerate_support(shape)
        print(shape,len(result),Counter(result.values()),flush=True)
