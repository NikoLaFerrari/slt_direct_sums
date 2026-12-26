from itertools import combinations,product
from functools import lru_cache

def cards(n,code):
    arcs=[(x,y) if code>>i&1 else (y,x)
          for i,(x,y) in enumerate(combinations(range(n),2))]
    return [(-1,-1)]+[(i,-1) for i in range(n)]+arcs
def steps(cards):
    n=len([1 for p,q in cards if q==-1])-1
    t=[[[] for _ in range(n)] for _ in cards]
    for i,(p,q) in enumerate(cards[1:],1):
        if q>=0:
            t[i][p].append(i)
            j=p+1
            t[i][q].append(j)
            t[j][q].append(i)
        else:
            t[i][p].append(0)
            t[0][p].append(i)
    return t
def joint(cards):
    n=len([1 for p,q in cards[0] if q==-1])-1
    T=[steps(c) for c in cards]
    st=list(product(*(range(len(c)) for c in cards)))
    ids={s:i for i,s in enumerate(st)}
    t=[]
    for s in st:
        w=[]
        for i in range(n):
            pos=[a[x][i] for a,x in zip(T,s)]
            w.append({ids[u] for u in product(*([x]+p for x,p in zip(s,pos)))
                      if u!=s or any(x in p for x,p in zip(s,pos))})
        t.append(w)
    return [[c[i] for c,i in zip(cards,s)] for s in st],t
def simulate(a,b,internal=(0,1),rules=(((2,1),),((2,0),(3,2)),((2,2),(3,1)))):
    state,t=joint([a,b])
    W=[set(range(len(t))) for _ in rules]
    while True:
        old=[len(w) for w in W]
        for j,r in enumerate(rules):
            W[j]={x for x in W[j] if all(not t[x][i].isdisjoint(W[k]) for i,k in r)
            and all(not t[x][i].isdisjoint(W[j]) for i in internal)}
        if not W[0]:return
        if [len(w) for w in W]==old:
            return [[state[i] for i in sorted(w)] for w in W]

def run():
    aa=[cards(4,k) for k in range(64)]
    for x,a in enumerate(aa):
        for y,b in enumerate(aa[:x+1]):
            z=simulate(a,b)
            if z:
                print(x,y,a[5:],b[5:])
                for w in z:print(len(w),w[:10])
                return
    print("none")
if __name__=="__main__":run()
