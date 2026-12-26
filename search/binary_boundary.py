"""Reduced four-ternary projection test for the TTBB marginal."""
from collections import defaultdict
from itertools import product, combinations
from pathlib import Path
from search_ds import Formula, forbid_pseudocube
from rank_budget import bound


def encode(cap,path):
    words=list(product(range(3),repeat=4))
    form=Formula()
    present={w:form.var() for w in words}
    boundary={w:form.var() for w in words}
    for x,y in product(range(3),repeat=2):
        form.add(*(v for w,v in present.items() if w[:2]==(x,y)))
    for i in [2,3]:
        for x in range(3):form.add(*(v for w,v in present.items() if w[i]==x))
    for w,v in present.items():
        others=[[present[w[:i]+(a,)+w[i+1:]] for a in range(3) if a!=w[i]] for i in range(4)]
        for i in range(4):
            if i<2 or w[i]!=2:form.add(-v,*others[i])
            else:form.add(-v,*others[i],boundary[w])
        form.add(-v,*others[2],*others[3])
    # Any member lacking a move on either T input has both binary flips at
    # every occupied binary corner. Hence its full binary square is present.
    bn=list(boundary.values())
    bound(form,bn,cap)
    # Normalize a missing T direction and both pure labels. The remaining T
    # value can be central or the first singleton under label symmetries.
    anchors=[]
    for y in (0,2):
        flag=form.var()
        anchors.append(flag)
        form.add(-flag,present[0,0,2,y])
        for a in (0,1):form.add(-flag,-present[0,0,a,y])
    form.add(*anchors)
    for i,j in combinations(range(4),2):
        obs={p:form.var() for p in product(range(3),repeat=2)}
        for w,var in boundary.items():form.add(-var,obs[w[i],w[j]])
        forbid_pseudocube(form,obs,False)
    forbid_pseudocube(form,present,False)
    form.write(path)
    return form.variables,form.clauses

if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cap",type=int)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    print(encode(args.cap,args.output))
