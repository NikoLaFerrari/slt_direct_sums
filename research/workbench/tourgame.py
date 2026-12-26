from itertools import product,combinations,permutations
from collections import Counter
import random

def tournament(n,mask):
    return [sum(1<<j for j in range(n) if (i,j) in mask) for i in range(n)]
def cyclic(n,s):
    return tournament(n,[(i,(i+j)%n) for i in range(n) for j in s])
def games(n):
    return [tournament(n,E) for E in product(*[[(i,j),(j,i)]for i,j in combinations(range(n),2)])]
def options(t):
    return [()] + [(p,) for p in range(len(t))]+[(p,q) for p,b in enumerate(t)for q in range(len(t)) if b>>q&1]
def simple(ts,verbose=False):
    n=len(ts[0])
    rows=[(p,0,())for p in [()]]
    for t in ts:
        nxt=[]
        for loc in options(t):
            m=sum(1<<j for j in loc)
            for s,b,ns in rows:
                if not(m&b): nxt.append((s+(loc,),m|b,ns+(loc[-1:] or (),)))
        rows=nxt
    good={}
    for s,b,ns in rows:
        L=[]
        for j in range(n):
            line=[]
            for i,(l,t) in enumerate(zip(s,ts)):
                def put(x):
                    line.append(s[:i]+(x,)+s[i+1:])
                if b>>j&1:
                    if l and l[-1]==j:put(l[:-1])
                    if len(l)==2 and l[0]==j:put(l)
                else:
                    if not l or (len(l)==1 and t[l[0]]>>j&1):
                        put(l+(j,))
            L.append(line)
        good[s]=L
    if verbose:print('start',len(good))
    while good:
        new={s:L for s,L in good.items() if all(any(v in good for v in ns) for ns in L)}
        if verbose: print(len(new),Counter(tuple(sorted(map(len,s)))for s in new))
        if new==good:break
        good=new
    return set(good)

if __name__=="__main__":
    for t in [cyclic(3,[1]),[6,4,0]]:
        print(t)
        for u in games(3):
            ans=simple([t,u])
            print(' ',u,len(ans), 'singles',[s for s in sorted(ans)if sum(map(len,s))==1])
    for n in (5,7):
        for s in product(*[(j,n-j)for j in range(1,(n+1)//2)]):
            print(n,s)
            t=cyclic(n,s)
            if simple([t]*((n+1)//2),True):print('SUCCESS',n,s);break
        if n>5:break
