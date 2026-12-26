from fc import *
from meld import V,compat,reps
if __name__=='__main__':
 T=getpairs(); d={x:Counter(x|a|b for a,b in ps) for x,ps in T.items()}
 for x,q in d.items():
    g=[f for f in maps() if image(x,f)==x]
    print(x,len(q),Counter(m.bit_count() for m in q),len({min(image(m,f) for f in g) for m in q}),q.most_common(5))
