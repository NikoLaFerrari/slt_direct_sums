from itertools import combinations
def axes(k,n=7):
 return [sum(1<<i for i in c)for c in combinations(range(n),k)]
allaxes=axes(3)
shadow={t:sum(1<<j for j in range(128)if (t|j)==t)for t in allaxes}
def enumerate_low(k,m=0):
    D=sum(1<<j for j in range(4*(2**max(m,0)))if (j&~3).bit_count()<=1) if m>=0 else 0
    assert D.bit_count()==(m+1)*4
    options=[t for t in allaxes if not (1<<t)&D]
    cap=4*k+2*(m+1)
    def step(Q,rem,begin,path):
        if not rem:
            yield 2*(cap-Q.bit_count()),path
            return
        cost=cap-Q.bit_count()-rem
        for i in range(begin,len(options)-rem+1):
            t=options[i]
            w=Q|shadow[t]
            if w.bit_count()>cap-rem+1:continue
            yield from step(w,rem-1,i+1,path+(t,))
    yield from step(D,k,0,())
if __name__=='__main__':
 for k in range(2,7):
    for m in range(-1,6):
        best=-1;passes=0;bestj=0;all7=0
        for gap,p in enumerate_low(k,m):
            if gap<6 or (gap<8 and m%2):continue
            if gap>best:best=gap;bestj=p
            passes+=1
            q=3 if m>=0 else 0
            for t in p:q|=t
            if q==127:all7+=1
        print(k,m,passes,all7,best,bestj,flush=True)

