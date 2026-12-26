from exsmall7 import *
def small():
 pl,start,D=smp()
 m,b=pl.numpy()
 mm=m[:start,:];bb=b[:start]
 u=m[start:,:].toarray()
 assert not np.any(b[start:])
 known=set()
 cuts=[]
 co=np.ones(8)
 init=np.array([10864367802,5751478878,638589954,19398033666,11414253198,8320559214,7864112745,236432848*3],dtype=float)
 init=init/init[-1]
 s=D@init
 known.update(int(j) for j in np.argsort(s)[:120])
 for it in range(120):
    idx=sorted(known)
    constr=[LinearConstraint(D[idx],lb=0),LinearConstraint(np.ones((1,8)),lb=1)]
    if cuts:constr.append(LinearConstraint(np.array(cuts),lb=0.005))
    r=milp(co,integrality=co,constraints=constr,options={'threads':1,'time_limit':5,'mip_rel_gap':0})
    if r.x is None:print('no answer',r.message);break
    Y=np.rint(r.x).astype(np.int64)
    loss=D@Y
    if loss.min()<0:
        known.update(int(j) for j in np.argpartition(loss,12)[:12] if loss[j]<0)
        continue
    a=linprog(Y@u,A_ub=mm,b_ub=bb,method='highs',options={'threads':1})
    if a.status==3:
        a=linprog(Y@u,A_ub=mm,b_ub=bb,bounds=(0,5000),method='highs',options={'threads':1})
    assert not a.status
    print(it,r.fun,*Y,round(a.fun,6),len(idx),len(cuts),flush=True)
    if a.fun>1e-6:
        q=LP();q.rows=pl.rows[:start];q.V=pl.V;q.names=pl.names[:start]
        q.le(sum(int(c)*e for c,e in zip(Y,pl.rows[start:])),0,'local')
        y=q.solve(dual=1)
        if y.status:print('bad candidate');break
        wt=exact(q,y.x)
        e=sum((q.rows[i]*w for i,w in wt),E())
        assert all(w>0 for _,w in wt) and all(t>=0 for t in e.values()) and e.get(None,0)>0
        print(len(wt),max(w for _,w in wt),e.get(None),np.count_nonzero(loss==0))
        print(D[loss==0][:20])
        return
    cuts.append(u@a.x)
if __name__=='__main__':small()
