from random import randrange, sample,random
import math
def test(Z,i,k):
    n=len(Z)
    V=[{} for _ in range(n*2)]
    def edge(a,b):
        V[a][b]=1
        V[b][a]=1
    for v,z in enumerate(Z):
        if v%3==i:
            edge(v,v+n)
        else:
            for w in z:
                if w%3==i: edge(v, w+(n if v%3==(i+1)%3 else 0))
                else: edge(v,w)
    removed=rounds=0
    while True:
        t=[x for x,s in enumerate(V) if 0<len(s)<=k]
        if not t:break
        for u in t:
            for v in V[u]: V[v].pop(u)
            V[u]={}
        rounds+=1
        removed+=len(t)
    return sum(len(x) for x in V),rounds
def go(k,m=12):
    n=3*m
    def initial():
        Z=[set() for _ in range(n)]
        for t in range(m):
            for i in range(3):
                for h in range(k):
                    x=3*t+i;y=3*((t+h)%m)+(i+1)%3
                    Z[x].add(y);Z[y].add(x)
        return Z
    def score(Z):
        return sum(test(Z,i,k)[0] for i in range(3))
    Z=initial()
    best=cur=score(Z)
    for z in range(20000):
        while True:
            x,y=sample(range(n),2)
            v,w=map(lambda a:sample(list(Z[a]),1)[0],[x,y])
            if v!=w and x%3!=w%3 and y%3!=v%3 and v not in Z[y] and w not in Z[x]:break
        def switch(v,w):
            Z[x].remove(v);Z[v].remove(x)
            Z[y].remove(w);Z[w].remove(y)
            Z[x].add(w);Z[w].add(x)
            Z[y].add(v);Z[v].add(y)
        switch(v,w)
        c=score(Z)
        if c<best:
            best=c
            print(k,m,z,c,[test(Z,i,k) for i in range(3)],flush=True)
            if c==0:
                print(Z);return
        if c<=cur or random()<math.exp((cur-c)/(1+14*math.exp(-z/7000))):
            cur=c
        else:switch(w,v)
if __name__=='__main__':
    for k,m in [(2,8),(2,12),(3,12),(4,18)]: go(k,m)
