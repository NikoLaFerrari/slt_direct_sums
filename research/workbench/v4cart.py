from v4pure import *
def liftcart(size,long,boxes,hs,powers):
    m=len(size)
    full=(1<<m)-1
    def rows():
        for l in long:
            w=sum(1<<(j*m)for j in bits(equation(l)))
            for j in bits(boxes):yield w<<j
        for h in hs:
            for i in bits(full^powers[h]):yield (h&boxes)<<(i*m)
    basis=echelon(rows())
    if len(basis)==m*boxes.bit_count():return hs
    return tuple(h for h in hs if all(not reduce_row((h&boxes)<<(i*m),basis)for i in bits(powers[h])))
def strength(T,tab,score=False):
    p,hs=split(T)
    m=len(p)
    full=(1<<m)-1
    L=long_lines(p)
    sizes=tuple(map(len,p));budget=8*(1<<len(tab))-2*len(T)
    maps=[[mapped(b,tab,s) for b in p]for s in(0,1)]
    powers={}
    for h in hs:
        r=[set.union(*(v[j]for j in bits(h)))for v in maps]
        powers[h]=sum(1<<j for j in range(m)if maps[0][j]<=r[0] and maps[1][j]<=r[1])
    for nb in cheap_subsets(sizes,budget):
        ok=survive(sizes,L,full^nb,hs)
        if ok:
            while True:
                g=liftcart(sizes,L,full^nb,ok,powers)
                if reduce(or_,g,0)!=full:break
                if g==ok:return nb,len(g)
                ok=g
if __name__=='__main__':
    tt=tables()
    cc=Counter()
    for i,(w,T,_)in enumerate(data('uniq.dat')):
        for tab in tt[i]:
            if tab[0][0]>tab[0][1]:continue
            u=strength(T,tab)
            cc[w,len(T),bool(u)]+=1
    print(cc)
    from v4pairdown import tab4
    exec(open('v4apply.py').read().replace("v4x.log","v4down.log").split("def mapped")[0]);tt=tables()
    cc=Counter()
    for i,(w,T,_) in enumerate(data4('after4.dat')):
        size,long=signature(T)
        for tab in tab4(tt[4*i:4*i+4]):
            u=strength(T,tab)
            cc[size,bool(u)]+=1
    print(cc)

