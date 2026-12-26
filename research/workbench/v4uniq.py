from v4pe import *
from itertools import product
def canonical(T):
    widths=[len(set(t[i]for t in T)) for i in range(3)]
    def key3(i,j,k):
        # Label unique colors by row frequency and neighbors thereof
        xyz=[i,j,k]
        maps=[[0]*widths[l]for l in range(3)]
        for _ in range(5):
            color=[]
            for l in range(3):
                sig=[(maps[l][a],tuple(sorted(tuple(maps[x][t[x]] for x in xyz if x!=l) for t in T if t[l]==a)))for a in range(widths[l])]
                h={key:z for z,key in enumerate(sorted(set(sig)))}
                color.append([h[key]for key in sig])
            if color==maps:break
            maps=color
        def perm(i):
            groups=[[z for z,r in enumerate(maps[i])if v==r]for v in sorted(set(maps[i]))]
            # permute the first two axes
            for pieces in product(*(permutations(a)for a in groups)):
                p=sum(pieces,())
                yield [p.index(x)for x in range(widths[i])]
        def encode(a,b):
            L=[0]*widths[k]
            for t in T:L[t[k]]|=1<<(a[t[i]]*widths[j]+b[t[j]])
            return tuple(sorted(L))
        return min(encode(a,b) for a,b in product(perm(i),perm(j)))
    return tuple(sorted(widths)),min(key3(*a)for a in permutations(range(3)) if list(map(widths.__getitem__,a))==sorted(widths))
if __name__=='__main__':
    d={}
    counter=Counter()
    with open('uniq.dat','wb')as out:
        for i,(w,T,raw)in enumerate(data('upass.dat')):
            sig=canonical(T)
            if sig not in d:
                d[sig]=len(d)
                raw.tofile(out)
                counter[(sig[0],len(T))]+=1
    print(i+1,len(d),counter)

