from mixstrength import *
def detail(M,N,total,bs,Z,x,hist,result):
    def value(t):return round(sum(float(result.x[v])*k for v,k in t),3)
    for p in (0,1,2):
        for e in ('F','U','V'):
            print('p',p,'e',e,'z',[value(Z[s,p,e]) for s in range((2 if e=='V' else 3)+1)],'N',[value(N[p,r,e]) for r in range(6-p)])
    for p in (0,1,2):
        print('p',p)
        for k in ('V','U'):
            xx=Counter()
            for v,desc,bit in hist[p,k]:
                u=(sum(x>=3 for x in desc),int(0 in desc),bit)
                xx[u]+=result.x[v]
            print(k,[(u,round(float(z),2)) for u,z in sorted(xx.items()) if z>0.01])
        if p:
            for r in range(6-p):
                z=Counter()
                for v,(a,b) in x[p,0,r,'V']:
                    if not result.x[v]:continue
                    k1= (int(bool(a))+int(bool(b)),int((a|b)==a or (a|b)==b),int(a==b),int(even(p,a&b)>0),int((a and not border(p,a)) or (b and not border(p,b))))
                    z[k1]+=result.x[v]
                print(r,[(u,round(float(r1),3)) for u,r1 in z.items() if r1>0.01])
    print("counts s=3",flush=True)
    for p in (1,2):
        g=Counter()
        for v,h in x[3,p,0,'F']:
            g[(h.bit_count(),border(3,h).bit_count())]+=result.x[v]
        print('A',p,sorted((u,round(float(z),3)) for u,z in g.items() if z>0.01))
if __name__=='__main__':
    args=list(map(int,sys.argv[1:5]))
    d=trial(b2min=args[0],b2max=args[1],b1min=args[2],b1max=args[3]);M=d[0]
    extra(*d)
    res=M.solve([])
    if res.success:
        pickle.dump((d[1],d[3:],res),open('ms-res.pickle','wb'))
        detail(*d,res)
