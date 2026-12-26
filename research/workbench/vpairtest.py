from vpairs import *
def direct(n=164):
 T={w[1:]for w in pi.seed(n)}
 vp=(1,1,1,2);p=(0,1,0,2)
 used=sorted({(j,x)for v in T for j,x in enumerate(v)} - set(enumerate(vp)) - {(0,0)})
 c=Counter();e=0
 for bits in range(1<<len(used)):
  d={(1,1)}|{q for j,q in enumerate(used)if bits>>j&1}
  W={tuple((a,int(b and (i,a)in d))for i,a in enumerate(w))for b in (0,1)for w in T}
  for free in [False,True]:
   K=set(W)
   while K:
    initial=len(K)
    for i in [3,0,2,1]:
     keys=Counter(w[:i]+w[i+1:]for w in K)
     K={w for w in K if keys[w[:i]+w[i+1:]]>1 or (i==1 and free and tuple(x for x,b in w)==p)}
    if len(K)==initial:break
   R={tuple(a for a,b in w)for w in K}
   c[free,len(R)]+=1
   if free:
    assert p in R
    assert {w for w in W if tuple(a for a,b in w)==p}<=K
 print(used)
 print(c[False,0],min(i for t,i in c if t),max(i for t,i in c if t),sum(v for (t,k),v in c.items()if t))
if __name__=="__main__":direct()
