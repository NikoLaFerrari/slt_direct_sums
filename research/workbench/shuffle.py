from itertools import combinations,product
from collections import Counter
import itertools

def kernel(T,k=3):
    R=set(T);m=len(next(iter(R),()))
    while R:
        old=len(R)
        for i in range(m):
            cnt=Counter(r[:i]+r[i+1:] for r in R)
            R={r for r in R if cnt[r[:i]+r[i+1:]]>=k}
        if old==len(R):return R
    return R
def proj(T,X):
    return {tuple(r[i] for i in X) for r in T}
def ds1(H):
    return not any(kernel(proj(H,X),2) for X in combinations(range(len(next(iter(H)))),2))
def shuffle(H,G):
    m=len(next(iter(H)))
    return {tuple((c,r) for c,r in enumerate(()) ) if False else
           tuple((a,u[i] if a==0 else v[i]) for i,a in enumerate(w))
           for u in H for v in G for w in product(range(2),repeat=m)}
def lines():
    return {(0,)*i+(3,)+(0,)*(2-i) for i in range(3)}
def tri():
    return {(i,)*3 for i in range(3)}|{(i,)*j+(3,)+(i,)*(2-j) for i in range(3) for j in range(3) if j!=i}
if __name__=="__main__":
    H=tri()
    print(H,ds1(H))
    R=shuffle(H,H)
    K=kernel(R)
    print(len(R),len(K))
    print(sorted(K)[:12])
