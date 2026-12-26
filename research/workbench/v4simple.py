from v4cross import *
def simple(T,tab,opt=0):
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
    subs=sorted(cheap_subsets(sizes,budget),key=int.bit_count,reverse=True)
    tested=[]
    for nb in subs:
        if any(not (nb&~b)for b in tested):continue
        tested.append(nb)
        ok=hs if not opt&2 else survive(sizes,L,full^nb,hs)
        if ok:
            while True:
                g=cross(sup,full^nb,ok)
                if reduce(or_,g,0)!=full:break
                if g==ok or not opt&1:return nb,len(g)
                ok=g
if __name__=='__main__':
    tt=tables()
    cc=Counter()
    for i,(w,T,_)in enumerate(data('uniq.dat')):
        for num,tab in enumerate(tt[i]):
            if tab[0][0]>tab[0][1]:continue
            u=simple(T,tab)
            if u:
                v=simple(T,tab,1)
                cc[w,len(T),bool(v)]+=1
                print(i,num,w,len(T),u,v,flush=True)
    print(cc)

