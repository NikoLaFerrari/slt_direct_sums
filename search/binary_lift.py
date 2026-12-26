"""Exact four-ternary projection and full binary-square budget in shape TTBB."""
from itertools import product
from search_ds import forbid_pseudocube
from rank_budget import bound


def add_binary_lift(form,member,cap,template=None):
    observed={}
    full={}
    for x,y,a,b in product(range(3),repeat=4):
        u=(x,y,a,b)
        corners=[member[a,b,c,d][3*x+y] for c,d in product(range(2),repeat=2)]
        v=form.var(); observed[u]=v
        for n in corners:form.add(-n,v)
        form.add(-v,*corners)
        full[u]=form.var()
        form.add(*(-n for n in corners),full[u])
        for n in corners:form.add(-full[u],n)
        if template is not None:
            form.add(v if u in template else -v)
    bound(form,list(full.values()),cap)
    # A missing ternary direction in the projected four-input trace must be
    # a central T label. Choose both pure labels and the T-axis symmetrically.
    anchors=[]
    for b in (0,2):
        pick=form.var()
        anchors.append(pick)
        form.add(-pick,observed[0,0,2,b])
        for a in (0,1):form.add(-pick,-observed[0,0,a,b])
    form.add(*anchors)
    for u,v in observed.items():
        for i in (2,3):
            ns=[observed[u[:i]+(t,)+u[i+1:]] for t in range(3) if t!=u[i]]
            form.add(-v,*ns,full[u])
    forbid_pseudocube(form,observed,False)
