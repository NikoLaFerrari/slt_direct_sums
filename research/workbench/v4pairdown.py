from v4apply import *
def triplefile():
    with open('fourto3.dat','wb')as out:
        for w,T,_ in data4('after4.dat'):
            for idx in combinations(range(4),3):
                P=proj(T,idx)
                assert all(len(l)>1 for l in lines(T))
                array('H',[5,5,5,len(P)]+[a+5*(b+c*5)for a,b,c in P]).tofile(out)
def tab4(tt):
    idx=list(combinations(range(4),3))
    for a,b in product(tt[0],tt[1]):
        if a[:2]!=b[:2]:continue
        v=a+b[2:]
        if all(tuple(v[i]for i in q)in h for q,h in zip(idx[2:],tt[2:])):
            yield v
if __name__=='__main__':
    import sys
    if not sys.argv[1:]:
        triplefile();quit()
    txt=open('v4apply.py').read().replace("v4x.log","v4down.log").split("def mapped")[0]
    exec(txt)
    tt=tables()
    assert len(tt)==4*38
    cc=Counter()
    for i,(w,T,_)in enumerate(data4('after4.dat')):
        for tab in tab4(tt[4*i:4*i+4]):
            size,long=signature(T)
            rankpass=all(sum(rank(mapped(A,tab,s))for s in range(2))<4 for A in closures(T)if len(T)+3*len(A)>=64)
            cc[size,rankpass]+=1
            if rankpass and cc[size,rankpass]==1:print(i,tab,size,long)
    print(cc)

