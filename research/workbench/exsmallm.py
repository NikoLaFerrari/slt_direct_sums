from exsmall7 import *
def small():
 pl,start,D=smp()
 m,b=pl.numpy()
 mm=m[:start,:];bb=b[:start]
 u=m[start:,:].toarray()
 assert not np.any(b[start:])
 init=np.array([10864367802,5751478878,638589954,19398033666,11414253198,8320559214,7864112745,236432848*3],dtype=float)
 init=init/init[-1]
 s=D@init
 known=D[s<4,:]
 solves=0
 cuts=[]
 import itertools as it
 for price in range(1,150):
    Z=np.rint(price*init).astype(np.int64)
    shifts=np.array([a+(0,) for a in it.product(range(-1,2),repeat=7)])
    Y=Z+shifts
    Y=Y[np.all(Y>=0,axis=1)]
    Y=Y[(Y@known.T).min(axis=1)>=0]
    if cuts:Y=Y[(Y@np.array(cuts).T).min(axis=1)>1.e-6]
    for v in Y:
        if cuts and (np.array(cuts)@v).min()<=1.e-6:continue
        loss=D@v
        if loss.min()<0:continue
        solves+=1
        a=linprog(v@u,A_ub=mm,b_ub=bb,method='highs',options={'threads':1})
        if a.status==3:
            a=linprog(v@u,A_ub=mm,b_ub=bb,bounds=(0,5000),method='highs',options={'threads':1})
        assert not a.status
        if a.fun>1e-6:
            q=LP();q.rows=pl.rows[:start];q.V=pl.V;q.names=pl.names[:start]
            q.le(sum(int(c)*e for c,e in zip(v,pl.rows[start:])),0,'local')
            y=q.solve(dual=1)
            if y.status:print('bad candidate');break
            wt=exact(q,y.x)
            e=sum((q.rows[i]*w for i,w in wt),E())
            assert all(w>0 for _,w in wt) and all(t>=0 for t in e.values()) and e.get(None,0)>0
            print('price',price,*v,'margin',a.fun,'solves',solves,flush=True)
            print(len(wt),max(w for _,w in wt),e.get(None),np.count_nonzero(loss==0))
            print(D[loss==0][:20])
            return
        cuts.append(u@a.x)
    if price%5==0:print(price,solves,len(Y),flush=True)
if __name__=='__main__':small()
