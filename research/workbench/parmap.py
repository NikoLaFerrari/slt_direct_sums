from parreach import *
def addmap(s,l,labels):
    m=len(s)
    ix={(i,k):0 for k,z in enumerate(labels) for i in bits(z)}
    codes={p:i for i,p in enumerate(ix)}
    clusters=list(range(len(codes)))
    long=[]
    def line(ls):
        if not ls:return
        assert len(ls)>1
        if len(ls)==2:
            x,y=[clusters[j] for j in ls]
            if x!=y:
                for k,v in enumerate(clusters):
                    if v==y:clusters[k]=x
        if len(ls)>2:long.append(ls)
    for k,z in enumerate(labels):
        for c in l:line([codes[i,k] for i in c if z>>i&1])
    for i in range(m):line([v for (u,k),v in codes.items() if u==i])
    val=Counter()
    for (i,k),v in codes.items():val[clusters[v]]+=s[i]
    order={i:j for j,i in enumerate(sorted(val,key=lambda i:(val[i],i)))}
    sizes=tuple(val[i] for i in order)
    lines=tuple(sorted(set(tuple(sorted(order[clusters[x]] for x in c)) for c in long)))
    return sizes,lines,{(i,k):order[clusters[v]] for (i,k),v in codes.items()}

