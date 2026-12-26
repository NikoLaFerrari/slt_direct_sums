from v4simple import *
exec(open('v4apply.py').read().replace("v4x.log","v4all.log").split("def mapped")[0])
@lru_cache(None)
def tryfast(sizes,L):
    budget=64-2*sum(sizes)
    full=(1<<len(sizes))-1
    hs=tuple(layers(sizes,L))
    subs=sorted(cheap_subsets(sizes,budget),key=int.bit_count,reverse=True)
    tested=[]
    for nb in subs:
        if any(not (nb&~b)for b in tested):continue
        tested.append(nb)
        g=lift(sizes,L,full^nb,hs)
        if reduce(or_,g,0)==full:return nb
def pre():
    n=0
    cc=Counter()
    tt=tables()
    with open('fastids','w') as stream:
        for i,(w,T,_)in enumerate(data('tpass.dat')):
            z=tryfast(*signature(T))
            if z!=None:
                n+=len(tt[i])
                cc[w]+=1
                print(i,file=stream)
        print(cc,n,tryfast.cache_info())
def final():
    tt=tables()
    ids=set(map(int,open('fastids')))
    cc=Counter()
    for i,(w,T,_)in enumerate(data('tpass.dat')):
        if i not in ids:continue
        for num,tab in enumerate(tt[i]):
            if tab[0][0]>tab[0][1]:continue
            u=simple(T,tab)
            if u:
                cc[w,len(T),u]+=1
                if cc[w,len(T),u]==1:print(i,num,w,len(T),u,flush=True)
        if i%100==0:print('@',i,flush=True)
    print(cc)
if __name__=='__main__':
    pre()
    final()

