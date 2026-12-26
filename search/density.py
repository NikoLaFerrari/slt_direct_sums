"""Refined finite fiber bound, using degree-one and degree-two ranks over GF(2)."""
from itertools import combinations
from collections import Counter


def independent_rows(words,degree):
    cols={}
    basis={}
    independent=[]
    axes=range(len(words[0]))
    subsets=[s for k in range(degree+1) for s in combinations(axes,k)]
    for w in words:
        keys=[(s,tuple(w[i] for i in s)) for s in subsets]
        mask=sum(1<<cols.setdefault(t,len(cols)) for t in keys)
        while mask:
            p=mask.bit_length()-1
            if p not in basis:
                basis[p]=mask
                independent.append(w)
                break
            mask^=basis[p]
    return independent


def statistics(words):
    words=sorted(set(words))
    n=len(words)
    lines=[Counter(w[:i]+w[i+1:] for w in words) for i in range(len(words[0]))]
    cost=sum(n-len(lines_i) for lines_i in lines)
    r1,r2=[len(independent_rows(words,k)) for k in (1,2)]
    return dict(rows=n,r1=r1,r2=r2,fiber_cost=cost,violation=cost+1+r1+r2-3*n)


if __name__=="__main__":
    import argparse,json
    from pathlib import Path
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("rows",type=Path)
    print(statistics([tuple(x) for x in json.loads(p.parse_args().rows.read_text())]))
