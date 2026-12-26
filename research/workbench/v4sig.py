from v4uniq import *
from parity_size import pair_key
def pair(T,a,b):return tuple(set((x[a],x[b])for x in T))
def pairname(T,i,j):
    p=pair(T,i,j)
    a,b=[len(set(t[q]for t in T))for q in (i,j)]
    if a>b:return pairname(T,j,i)
    return a,b,len(p),min(pair_key(p,b),pair_key([(x,y)for y,x in p],a))if a==b else pair_key(p,b)
if __name__=='__main__':
 names={}; signatures=Counter()
 for w,T,_ in data('uniq.dat'):
    sig=tuple(sorted(names.setdefault(pairname(T,i,(i+1)%3),len(names)) for i in range(3)))
    signatures[sig]+=1
 print(len(signatures));print(sorted(signatures.items())[:50]);print(len(names));print(list(names.items())[:20]);
 for i,(w,T,_) in enumerate(data('uniq.dat')):
    sz,ll=signature(T)
    a=len(layers(sz,ll));sol=run(sz,ll)
    print(i,w,len(T),len(sz),a,sol,sz)
