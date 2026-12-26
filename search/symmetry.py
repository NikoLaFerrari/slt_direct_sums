"""Symmetry breaking for the residual tuple and pure-edge membership array."""
from itertools import permutations, product, combinations


def break_symmetry(form, kinds, support, groups, member):
    # A lexicographically largest member vector in every orbit meets all of
    # these inequalities simultaneously. Ignore coordinates fixed by a map.
    words = list(member)
    edges = [e for group in groups for e in group]
    group_id = {e:i for i,group in enumerate(groups) for e in group}
    identity = tuple(range(len(groups)))
    variables = [member[w][i] for w in words for i in identity]
    def require_max(transform, group_order=identity):
        permuted = [member[transform(w)][j] for w in words for j in group_order]
        previous = None
        for x,y in zip(variables,permuted):
            if x == y:
                continue
            start = [] if previous is None else [-previous]
            form.add(*start,x,-y)
            equal = form.var()
            form.add(*start,x,y,equal)
            form.add(*start,-x,-y,equal)
            previous = equal
    orders = set()
    for a,b,transpose in product(permutations(range(3)),permutations(range(3)),(False,True)):
        def edge(e):
            x,y = a[e//3],b[e%3]
            return 3*y+x if transpose else 3*x+y
        if all(edge(e) in group_id for e in edges):
            orders.add(tuple(group_id[edge(group[0])] for group in groups))
    for order in sorted(orders-{identity}):
        require_max(lambda w:w,order)
    for i,kind in enumerate(kinds):
        for a,b in combinations(range(4 if kind=="Q" else 2),2):
            def swap(w):
                x=w[i]
                return w[:i]+(b if x==a else a if x==b else x,)+w[i+1:]
            require_max(swap)
    for i,j in combinations(range(4),2):
        if kinds[i] == kinds[j]:
            def swap(w):
                v=list(w)
                v[i],v[j]=v[j],v[i]
                return tuple(v)
            require_max(swap)
