"""Exact checks for Conflicting assignments in agnostic direct sums.

No floating-point operations. Edge order uses the ranks of the marks, which
are distinct almost surely in the proof. Each possible vector of records
listed in increasing mark order is considered for up to five observations.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import product


def exp_bound(x):
    assert isinstance(x, (int, F)) and 0 <= x <= 12
    s = u = F(1)
    for i in range(1,49):
        u *= F(x,i)
        s += u
    return s, s+(u*x/49)/(1-F(x,50))


def decay(x):
    lo,hi = exp_bound(x)
    return 1/hi, 1/lo


def neglog(z):
    assert 0<z<1
    s = sum(z**i/i for i in range(1,49))
    return s, s+z**49/(49*(1-z))


def check_numbers():
    for x,sign in [(F(88,100),1),(F(90,100),-1),(F(20,21),-1)]:
        a,c = [y/2 for y in decay(x)]
        hlo,hhi = a/(1-a), c/(1-c)
        dlo,dhi = neglog(a)[0],neglog(c)[1]
        if sign>0:
            assert dlo>x*hhi
        else:
            assert dhi<x*hlo
        if x==F(20,21):
            assert hhi < F(24,100)
    assert neglog(decay(1)[0]/2)[0] > F(2032,10000)
    assert F(2032,10000)-F(12,1100) >= F(19,100)
    assert F(2032,10000)-F(12,3900) >= F(20,100)
    assert 75000*decay(5-F(25,72)+F(11,41))[1] < 600
    assert exp_bound(F(5,2))[0]>12
    assert exp_bound(F(19,5))[0]>44
    assert exp_bound(4)[0]>22
    rhs=F(1,2)-3*decay(4)[1]
    assert rhs > 0 and rhs**4>6000*decay(12)[1]
    print("Exponential, logarithmic and fourth moment margins passed")


def line(b,k,s,y):
    # L(y) = f(s) - f(s) g(k/s) (y-s)
    x=F(k,s)
    a,c = [b*z for z in decay(x)]
    low,high = (1-c)**k,(1-a)**k
    g0,g1 = x*x*a/(1-a),x*x*c/(1-c)
    # Product f g is enclosed by endpoint products, both factors positive.
    e0,e1 = low*g0*(s-y),high*g1*(s-y)
    return low+min(e0,e1),high+max(e0,e1)


def check_tangents():
    s=F(81,10)
    p=F(848,100)
    assert 7/F(88,100) < s < p < 8/F(90,100)
    assert 7 < 7/F(90,100) and 8/F(88,100) < 10
    assert line(F(1,2),7,s,0)[1] < F(4991,10000)
    for y in (7,10):
        assert (line(F(1,2),8,p,y)[0]
                -line(F(1,2),7,s,y)[1]) > F(5,10000)
    y=F(21,10)
    for b,gap in [(F(1,2),F(1,100)),(F(2,3),F(8,10000))]:
        assert line(b,1,F(34,25),y)[0] - line(b,2,y,y)[1] > gap
    assert (1+1/F(34,25))**2 > 3
    print("Two-name intercept and both first-contact margins passed")


def conflict(a,b):
    # 0 omitted, 1 equal to comparator, 2 different from comparator.
    return any(s and t and s!=t for s,t in zip(a,b))


def allsubmasks(mask):
    s=mask
    while True:
        yield s
        if not s:
            return
        s=(s-1)&mask


@lru_cache(None)
def run(edges, mask):
    pairs=[]
    free=mask
    for edge in edges:
        if free & edge == edge:
            pairs.append(edge)
            free ^= edge
    return tuple(pairs),free


def check_graphs(r,limit):
    records=list(product(range(3),repeat=r))
    conflicts=[[conflict(a,b) for b in records] for a in records]
    total=deletions=base_candidates=0
    for n in range(limit+1):
        ids=[1<<i for i in range(n)]
        all_rows=(1<<n)-1
        for seq in product(range(len(records)),repeat=n):
            total+=1
            bad=sum(ids[i] for i,a in enumerate(seq) if 2 in records[a])
            good=all_rows ^ bad
            edges=tuple(ids[i]+ids[j] for i in range(n) for j in range(i+1,n)
                        if conflicts[seq[i]][seq[j]])
            pairs,free=run(edges,all_rows)
            assert all(not (edge & free == edge) for edge in edges)
            assert (good & ~free).bit_count() <= bad.bit_count()
            for item in ids:
                # The vertex is matched iff some incident edge precedes the
                # neighbor's selected edge in the graph without the vertex.
                pre,old_free=run(edges,all_rows ^ item)
                if free & item:
                    assert pre==pairs and old_free==free ^ item
                safe=True
                for e in edges:
                    if e&item:
                        other=e ^ item
                        if not any((old & other) and old in edges[:edges.index(e)]
                                   for old in pre):
                            safe=False
                            break
                assert safe==bool(free&item)
                deletions+=1
            # Every possible set of designated matched good observations.
            for matched in allsubmasks(good):
                base_candidates+=1
                base=matched|bad
                selected,left=run(edges,base)
                feasible=not (left&matched)
                if feasible:
                    for item in ids:
                        if item&base:
                            continue
                        if not (run(edges,base|item)[1]&item):
                            feasible=False
                            break
                assert feasible==(matched==good & ~free)
                if feasible:
                    assert selected==pairs
    print("Tasks",r,"graphs",total,"insertions",deletions,
          "proposed bases",base_candidates)


if __name__=="__main__":
    check_numbers()
    check_tangents()
    check_graphs(2,5)
    check_graphs(3,3)
    print("All conflict checks passed.")
