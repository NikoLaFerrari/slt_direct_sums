from v4cart import *
def dual(indices,pivots):
    # Generate forms on 'indices' orthogonal to the span encoded by pivots
    for i in indices:
        if i+1 not in pivots:
            v=1<<i
            for j in sorted(pivots):
                if (pivots[j]&v).bit_count()%2:v|=1<<(j-1)
            yield v
def cross(sup,boxes,hs,extra=False):
    m=boxes.bit_length()
    if not m:return hs
    # reduce box variables to a chosen independent subfamily
    basis=echelon(h&boxes for h in hs)
    boxes=sum(1<<(i-1)for i in basis)
    idx=list(bits(boxes))
    absent={a:echelon(h&boxes for h in hs if not a&h)for group in sup for a in set(group.values())}
    @lru_cache(None)
    def coeff(i,j):
        return tuple(dual(idx,echelon(tuple(absent[i].values())+tuple(absent[j].values()))))
    cells=[];pos=[]
    for f,a in sup[0].items():
        for g,b in sup[1].items():
            valid=coeff(a,b)
            if valid:cells.append(tuple(zip(f,g)));pos.append(valid)
    # peel
    if not cells:return hs
    eq=[{}for _ in range(m)]
    vars=[]
    for w,c in zip(cells,pos):
        vv=[0]*m
        for y in c:
            for j in bits(y):vv[j]|=1<<len(vars)
            vars.append(y)
        for i in range(len(w)):
            key=i,w[:i]+w[i+1:]
            for j in idx:
                if vv[j]:eq[j][key]=vv[j]^eq[j].get(key,0)
    piv=echelon(v for e in eq for v in e.values())
    if extra:print('X',len(cells),len(hs),boxes,idx,len(vars),len(piv))
    if len(vars)==len(piv):return hs
    vals=[]
    for u in dual(range(len(vars)),piv):
        start=0
        for c in pos:
            end=start+len(c)
            v=0
            for j,x in enumerate(c,start):
                if u>>j&1:v^=x
            start=end
            if v:vals.append(v)
        if len(echelon(vals))>=len(idx):break
    bs=echelon(vals)
    return tuple(h for h in hs if not any((h&v).bit_count()%2 for v in bs.values()))
def check(T,tab,extra=False):
    p,hs=split(T)
    m=len(p)
    full=(1<<m)-1
    L=long_lines(p)
    sizes=tuple(map(len,p));budget=8*(1<<len(tab))-2*len(T)
    maps=[[mapped(b,tab,s) for b in p]for s in(0,1)]
    sup=[defaultdict(int),defaultdict(int)]
    for s in (0,1):
        for i,r in enumerate(maps[s]):
            for x in r:sup[s][x]|=1<<i
    for nb in cheap_subsets(sizes,budget):
        ok=survive(sizes,L,full^nb,hs)
        if ok:
            while True:
                g=cross(sup,full^nb,ok,extra)
                if reduce(or_,g,0)!=full:break
                if g==ok:return nb,len(g)
                ok=g
if __name__=='__main__':
    tt=tables()
    cc=Counter()
    for i,(w,T,_)in enumerate(data('uniq.dat')):
        for num,tab in enumerate(tt[i]):
            if tab[0][0]>tab[0][1]or not strength(T,tab):continue
            u=check(T,tab)
            cc[w,len(T),bool(u)]+=1
            if u:print(i,num,w,len(T),u,flush=True)
    print(cc)
    from v4pairdown import tab4
    exec(open('v4apply.py').read().replace("v4x.log","v4down.log").split("def mapped")[0]);tt=tables()
    cc=Counter()
    for i,(w,T,_) in enumerate(data4('after4.dat')):
        size,long=signature(T)
        for tab in tab4(tt[4*i:4*i+4]):
            u=check(T,tab)
            cc[size,bool(u)]+=1
    print(cc)

