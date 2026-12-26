from free7 import *
from gen_sign import exact
from scipy.optimize import milp,LinearConstraint,Bounds
def smp():
 pl,start,D=get('r','qr3.txt',('loc cut upper',))
 use=[1,2,5,6,9,10,11,12]
 assert [pl.names[start+j][0] for j in use]==['loc count neg','loc rows','loc edges neg','loc marked','loc balance neg','loc required','loc inactive','loc cut extra']
 D=D[:,use]
 D[:,-1]//=3
 e=[pl.rows[start+j] for j in use]
 e[-1]=E({k:n//3 for k,n in e[-1].items()})
 for i in [*range(1),]:pass
 pl.rows=pl.rows[:start]+e
 pl.names=pl.names[:start]+[pl.names[start+j] for j in use]
 return pl,start,D
def search():
 pl,start,D=smp()
 m,b=pl.numpy()
 G=-vstack((m.T,-b.reshape(1,-1))).tocsr()
 rhs=np.zeros(G.shape[0]);rhs[-1]=-1e-4
 costs=np.zeros(len(b));costs[start:]=[0,1,1,1,0,0,1,1]
 mask=np.zeros(len(b));mask[start:]=1
 known=set()
 for it in range(120):
    idx=sorted(known)
    ll=hstack([csr_matrix((len(idx),start)),-D[idx]])
    mat=vstack([G,ll])
    r=milp(costs,integrality=mask,constraints=LinearConstraint(mat,ub=np.r_[rhs,np.zeros(len(idx))]),options={'threads':1,'time_limit':4,'mip_rel_gap':0})
    if r.x is None:print('no answer',r.message);break
    Y=np.rint(r.x[start:]).astype(np.int64)
    loss=D@Y
    print(it,r.fun,*Y,loss.min(),len(idx),flush=True)
    if loss.min()>=0:
        q=LP();q.rows=pl.rows[:start];q.V=pl.V;q.names=pl.names[:start]
        q.le(sum(int(c)*e for c,e in zip(Y,pl.rows[start:])),0,'local')
        y=q.solve(dual=1)
        if y.status:print('bad candidate');break
        wt=exact(q,y.x)
        e=sum((q.rows[i]*w for i,w in wt),E())
        assert all(w>0 for _,w in wt) and all(t>=0 for t in e.values()) and e.get(None,0)>0
        print(len(wt),max(w for _,w in wt),e.get(None),np.count_nonzero(loss==0))
        print(D[loss==0][:20])
        break
    known.update(int(j) for j in np.argpartition(loss,12)[:12] if loss[j]<0)
if __name__=='__main__':search()

