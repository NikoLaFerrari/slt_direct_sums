from itertools import product, permutations
from box_parity import SPACES

def patterns():
    """Exceptional T lines, in private/private/central order."""
    out=set()
    for a,b,c in product(SPACES,repeat=3):
        if (a^b)&~c:continue
        if not any((x or y) and not (x^y)&~c for x,y in product(SPACES[a],SPACES[b])):
            out.add((a,b,c))
    ref=min(out);orbit=set()
    for p,q,swap in product(permutations(range(3)),permutations(range(3)),(False,True)):
        move=[3*q[y]+p[x] if swap else 3*p[x]+q[y] for x,y in product(range(3),repeat=2)]
        a,b,c=(sum(1<<move[i] for i in range(9) if m>>i&1) for m in ref)
        orbit.update(((a,b,c),(b,a,c)))
    assert orbit==out and len(out)==72
    return ref
