from parreach import *
import pickle
def coarse(x,l):
    s=[(x>>i)&1 for i in range(len(x) if not isinstance(x,int) else max(max(c) for c in l)+1)]
    order=sorted(range(len(s)),key=lambda i:s[i])
    t=tuple(sorted(tuple(sorted(order.index(i) for i in c)) for c in l))
    return canonical(tuple(sorted(s)),t)

def init(n):
    ok=pickle.load(open(f'pa{n}.pkl','rb'));S=set()
    for (s,l),q in ok.items():
        for h,masks in allowed(s,l,2*((3<<n)-sum(s))):
            S.add((*coarse(h,l),q))
    return S

def succ(state,mx=15,printbad=False):
    s,l,q=state
    m=len(s)
    if m>mx:raise ValueError(('mx',m))
    nb=sum(v<<i for i,v in enumerate(s))
    masks=inc_for(m,l,nb)
    if not masks:return
    for b in range(3,q+1):
        for labs in layers((1,)*m,l,1000,[(nb,masks)],b):
            r,t=add_color(tuple(1-v for v in s),l,labs)
            if easy(r,t):continue
            if freepar(r,t):
                if printbad:print('BAD',state,labs,r,t,flush=True)
                yield labs,None
            else:
                x=sum((v==0)<<i for i,v in enumerate(r))
                yield labs,(*coarse(x,t),b)

def search(n):
    S=init(n)
    print('start',n,len(S),flush=True)
    reached=set(S);parent={t:None for t in S}
    step=0
    def path(t):
        while parent[t]:
            print(t);t,ls=parent[t];print(ls)
        print('start',t)
    while S and step<5:
        D=set()
        for u in sorted(S,key=lambda t:(len(t[0]),sum(t[0]))):
            if len(u[0])>15:
                print('overflow');path(u);return
            for labs,v in succ(u):
                if v is None:
                    print('end',labs);path(u);return
                if v not in reached:
                    parent[v]=(u,labs)
                    reached.add(v);D.add(v)
        print(step,'new',len(D),sorted(Counter((len(s),sum(s)) for s,l,q in D).items())[:18],flush=True)
        S=D;step+=1
if __name__=='__main__':search(int(sys.argv[1]))
