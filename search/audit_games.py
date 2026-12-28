#!/usr/bin/env python3
"""Independent exact interval tests for Q3. No optimization package or grid.

The lower certificate enumerates response counts on two ordered observations.
The upper one covers the entire probability simplex by trilinearity. See
agnostic_boundary.tex for why the two certificates suffice for classification.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations, combinations_with_replacement, permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

PATH = ((0,0),(0,1),(1,0))
SQUARE = PATH + ((1,1),)
PAIRS = list(combinations_with_replacement(range(4),2))


def lower(square):
    """Check all possible responses to training on representatives with valid labels."""
    targets = SQUARE if square else PATH
    if square:
        floor = Q(63,320)
        laws = {v for a,b in permutations((5,0)) for c,d in permutations((12,3))
                for v in [(a,b,c,d),(c,d,a,b)]}
    else:
        floor = Q(265,1536)
        laws = {v for a,b,c,d in [(3,0,6,1),(0,4,0,1),(0,12,29,7)]
                for v in [(a,b,c,d),(c,d,a,b)]}
    # First discard invalid outputs on this family of laws by replacing them
    # with a valid bit. Training on i,i must copy its own bit (point mass).
    # If two conflicting observations give the same bit on both orders,
    # masses 3/4 (disfavored) and 1/4 there cost at least 7/32.
    assert 1 > Q(7,32) > floor > Q(1,8)
    assert Q(2,8) > floor
    constraints = []
    for p in sorted(laws):
        L = sum(p)
        opt = max(p[x]+p[2+y] for x,y in targets)
        constraints.append((tuple(p[i]*p[j] for i,j in PAIRS),
                            (p[1]-p[0],p[3]-p[2]),
                            L**2*(opt-p[0]-p[2])-floor*L**3))
    # A mixed pair produces 0,1 or 2 predictions of bit 1 per input across
    # its two orders. The two counts may be picked independently. Each pair
    # of valid different inputs imposes the uniform law's one-error test.
    candidates = repeated = 0
    for extra in product(range(2),repeat=4):
        options = []
        for i,j in PAIRS:
            if i==j:
                values = [(i,extra[i]) if i<2 else (extra[i],i-2)]
            elif i//2==j//2:
                values = [(1,k) if i<2 else (k,1) for k in range(3)]
            else:
                values = list(product(range(3),repeat=2))
                if (i,j-2) in targets:
                    # Each mistake costs 1/8 on this two-point law.
                    single = (extra[i]!=j-2)+(extra[j]!=i)
                    values = [(u,v) for u,v in values
                              if single+abs(u-2*i)+abs(v-2*(j-2))<=1]
            options.append(values)
        if all(options):
            repeated += 1
        for counts in product(*options):
            candidates += 1
            L0,L1 = zip(*counts)
            def margin(t):
                weights,(g,h),base = t
                return base-sum(w*(g*a+h*b) for w,a,b in zip(weights,L0,L1))
            # margin >= 0 iff the law incurs at least floor regret.
            assert any(margin(t)>=0 for t in constraints), (square,counts)
    assert (repeated,candidates)==((2,18) if square else (5,891))
    print("Square" if square else "Path","lower", floor, "survivors",
          repeated, "full response counts", candidates, "laws",len(laws))


def policy(i,j,square):
    """Bits to predict, indexed by input. 4 denotes a blank (path only)."""
    if square:
        # Clockwise cycle a -> c -> b -> d -> a. First bit at seen inputs.
        prediction = [None,None]
        for q in (i,j):
            if prediction[q//2] is None:
                prediction[q//2] = q%2
        if None in prediction:
            prediction[1-i//2] = (i%2)^(i//2)
        return tuple(prediction)
    table = (
        ("00","01","00","01","00"),
        ("11","10","10","10","10"),
        ("00","10","00","10","00"),
        ("01","01","11","01","01"),
        ("00","10","00","01","00"))
    return tuple(map(int,table[i][j]))


def midpoint(u,v):
    return tuple(x+y for x,y in zip(u,v))


def upper(square):
    """Cover the whole simplex. Store at each node the symmetric regret tensor.

    A node's tensor is 6 times the polarized regret at each vertex triple,
    scaled by the cube of their common denominator. Multilinearity updates
    the tensor exactly after an edge bisection. No decimal arithmetic.
    """
    targets = SQUARE if square else PATH
    cap = Q(199,1000) if square else Q(185,1000)
    assert cap < (Q(1,5) if square else Q(3,16))
    k = 4 if square else 5
    I = range(k)
    triples = list(combinations_with_replacement(I,3))
    look = {v:i for i,v in enumerate(triples)}
    edges = list(combinations(I,2))
    basis = [tuple(int(i==j) for j in I) for i in I]

    # Replacing an endpoint by a midpoint and scaling all vertices by two
    # replaces each tensor entry by the sum of eight entries, with repetition.
    def transform(a,b):
        new = [([i,i] if i!=a else [a,b]) for i in I]
        return [tuple(look[tuple(sorted(s))] for s in product(new[x],new[y],new[z]))
                for x,y,z in triples]
    change = {(a,b): transform(a,b) for a,b in permutations(I,2)}

    def compare(i,j,l,f):
        if l==4:
            return 0
        pred = policy(i,j,square)
        return int(f[l//2]==l%2) - int(pred[l//2]==l%2)

    leaves = depth = 0
    best = 0
    for f in targets:
        init = [sum(compare(i,j,l,f) for i,j,l in permutations(q)) for q in triples]
        work = [(basis,init,0)]
        while work:
            vertices,val,n = work.pop()
            assert n<80
            denom = 6*8**n
            maxim = max(val)
            if maxim*cap.denominator <= cap.numerator*denom:
                leaves += 1
                depth = max(depth,n)
                best = max(best,Q(maxim,denom))
                continue
            def size(pair):
                a,b = pair
                return sum((x-y)**2 for x,y in zip(vertices[a],vertices[b]))
            a,b = max(edges,key=size)
            twice = [midpoint(x,x) for x in vertices]
            for i,j in ((a,b),(b,a)):
                v = twice[:]
                v[i] = midpoint(vertices[i],vertices[j])
                t = [sum(val[z] for z in row) for row in change[i,j]]
                work.append((v,t,n+1))
    assert (leaves,depth)==((247,14) if square else (645,14))
    print("Square" if square else "Path","upper", cap,"leaves",leaves,
          "depth",depth,"worst leaf",best,flush=True)



def square_certificate():
    """Check all printed weighted squares against the ordered policies.

    Ordered triples account for multiplicities automatically, including
    repeated observations. No floating point numbers enter this check.
    """
    source = Path(__file__).resolve().parents[1] / "tex" / "agnostic_boundary.tex"
    rows = {"P00": [], "P10": [], "S00": []}
    for line in source.read_text().split(r"\label{sos}")[1].splitlines():
        if line.startswith(("P00 &", "P10 &", "S00 &")):
            block, denom, cell, *numbers = map(str.strip, line.removesuffix(r"\\").split("&"))
            assert len(numbers) == 5
            rows[block].append((int(denom), "abcdt".index(cell), tuple(map(int, numbers))))
    for block, length, scale, low, high in [
            ("P00", 4, 200, 5, 463),
            ("P10", 5, 1600, 0, 5679),
            ("S00", 6, 81000, 114, 283397)]:
        square = block.startswith("S")
        target = tuple(map(int, block[1:]))
        alphabet = range(4 if square else 5)
        cap = Q(199, 1000) if square else Q(37, 200)
        coeff = dict.fromkeys(combinations_with_replacement(alphabet, 3), 0)
        for i, j, k in product(alphabet, repeat=3):
            loss = 0
            if k != 4:
                h = policy(i, j, square)
                loss = int(target[k // 2] == k % 2) - int(h[k // 2] == k % 2)
            coeff[tuple(sorted((i, j, k)))] += scale * (cap - loss)
        assert len(rows[block]) == length
        for n, i, v in rows[block]:
            assert n > 0 and scale % (n * n) == 0 and i in alphabet
            assert not square or v[-1] == 0
            for j, k in product(alphabet, repeat=2):
                coeff[tuple(sorted((i, j, k)))] -= scale // (n * n) * v[j] * v[k]
        values = list(coeff.values())
        assert all(w.denominator == 1 and w >= 0 for w in values)
        assert (min(values), max(values)) == (low, high)
        print(block, "weighted squares", length, "residual", len(coeff),
              "integer coefficients in", (low, high), "scale", scale)


if __name__=="__main__":
    square_certificate()
    for game in (False,True):
        lower(game)
        upper(game)
