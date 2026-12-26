from v4four import *
def tables():
    by=[]
    for row in open('v4x.log'):
        if row.startswith('!'):break
        if row.startswith('*'):by.append([])
        else:
            t=row.split()
            by[-1].append(tuple(zip(t[::2],t[1::2])))
    return by
def mapped(T,tab,s):
    return set(tuple(tab[i][s][x]for i,x in enumerate(v))for v in T)
def degree(F):
    d=len(next(iter(F)))
    return {f:sum(any(f[:i]+f[i+1:]==g[:i]+g[i+1:] and f!=g for g in F)for i in range(d))for f in F}
def data4(name='v4four.dat'):
    t=array('H',open(name,'rb').read())
    i=0
    while i<len(t):
        m,n,k,a,s=t[i:i+5]
        yield (m,n,k,a),tuple((v%m,v//m%n,v//m//n%k,v//m//n//k)for v in t[i+5:i+5+s]),t[i:i+5+s]
        i+=5+s
def addby(count,T,tab):
    F,G=[mapped(T,tab,s) for s in range(2)]
    a,b=min(degree(F).values()),min(degree(G).values())
    count[tuple(sorted([a,b]))]+=1
def closures(T):
    parts=blocks(T)
    L=long_lines(parts)
    m=len(parts)
    full=(1<<m)-1
    incl=[0]*m
    for i in range(m):
        u={i}
        while True:
            new=u.copy()
            for l in L:
                left=[x for x in l if x not in u]
                if len(left)==1:new.update(left)
            if new==u:break
            u=new
        for j in u:incl[j]|=1<<i
    return tuple(tuple(t for i in bits(h) for t in parts[i])for h in set(incl))
def pseudo(T):
    return bool(T)and all(len(l)>1 for l in lines(T))
def proj(T,idx):
    return tuple(set(tuple(t[i]for i in idx)for t in T))
def core(T):
    while T:
        bad={l[0]for l in lines(T)if len(l)==1}
        if not bad:return T
        T=tuple(x for i,x in enumerate(T)if i not in bad)
    return ()
def rank(T):
    if not T:return -1
    d=len(next(iter(T)))
    for k in range(d,0,-1):
        for idx in combinations(range(d),k):
            if core(proj(T,idx)):return k
    return 0
if __name__=='__main__':
    tt=tables()
    cc=Counter()
    for i,(w,T,_)in enumerate(data('uniq.dat')):
        for tab in tt[i]:
            addby(cc,T,tab)
    print(cc)
    cc=Counter()
    with open('v4after.dat','wb') as out:
        for i,(w,T,raw)in enumerate(data4()):
            C=closures(T)
            if any(pseudo(x)for x in C):continue
            cc[w,len(T),len(blocks(T))]+=1
            raw.tofile(out)
    print(sum(cc.values()),cc)

