from itertools import product,combinations,combinations_with_replacement
from functools import lru_cache
def tables(a,b,m):
    return [t[::-1] for t in combinations_with_replacement(range(b+1),a) if sum(t)==m]
def maxim(a,b,c,ab,ac,bc):
    best=0;args=None
    t1=tables(a,b,ab);t2=tables(a,c,ac)
    for z in tables(b,c,bc):
        tab=[[sum(min(z[j],k) for j in range(i)) for k in range(c+1)] for i in range(b+1)]
        for x,y in product(t1,t2):
            n=sum(tab[i][j] for i,j in zip(x,y))
            if n>best:best=n;args=(x,y,z)
    return best,args
if __name__=="__main__":
    for a in range(2,8):
        D={m:maxim(a,a,a,m,m,m) for m in range(a,a*a+1)}
        for h in range(1,a):
            A=a*h*h; r=range(A,a**3+1)
            holes=[w for w in r if D[min(w//h,a*a)][0]<w]
            print('a',a,'h',h,'min',A,'next max',D[a*h][0],'holes',holes,flush=True)
        if a<5:
            for m,(v,k) in D.items():print('  ',a,m, v,k)
