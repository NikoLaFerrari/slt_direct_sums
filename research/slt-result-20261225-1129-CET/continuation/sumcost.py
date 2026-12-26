from math import comb
import sys
def costread(file):
 a,b=[list(map(int,l.split())) for l in open(file) if l.strip()]
 n=len(a).bit_length()-1
 assert len(a)==len(b)==1<<n
 M=[2*n]*(1<<n)
 for c in [a,b]:
    for s in range(1,1<<n):
        assert len({x&s for x,v in enumerate(c) if v<s.bit_count()})<1<<s.bit_count()
 for x,i in enumerate(a):
    for y,j in enumerate(b):
        if i+j<M[x|y]:M[x|y]=i+j
 v=[0]*(n+1)
 for x,w in enumerate(M):v[x.bit_count()]+=w
 return n,v,M,a,b
def evalp(p,n,v,*_):return sum(u*p**i*(1-p)**(n-i) for i,u in enumerate(v))/n
def readall(files=sys.argv[1:]):
 res=[costread(f)for f in files]
 for f,(n,v,M,a,b) in zip(files,res):
    print(f,v,'deficits',[v[i]/comb(n,i) for i in range(n+1)],'max',max(M))
    for c in a,b:
        print([i for i in range(1<<n) if c[i]==1],[i for i in range(1<<n)if c[i]==2])
    w,p=max((evalp(i/200,n,v),i/200)for i in range(201))
    print('max p',p,'val',w,'ratio',2/w)
 for i in range(30,81,3):
    p=i/100;print('%.2f'%p,*('%.5f'%(2/evalp(p,*q))for q in res))
if __name__=="__main__":readall()
