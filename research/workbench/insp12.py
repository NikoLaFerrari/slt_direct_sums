from exv3 import *
from scipy.sparse import hstack,vstack,csr_matrix
from scipy.optimize import linprog
def task(cfg=(),mode='fwzbhda',func=full10,display=True):
 lp,r,s=func(7,0,0,0,mode,*cfg)
 vv=target(r,s,mode)
 for a in lp.V:
    if a[0]==0:lp.eq(lp.x(*a),lp.x(1,*a[1:]),"av")
 d=prep('qgenout4.txt')
 # keep subset by separation with additional variables in LP using lazy row cuts over expanded target
 data=np.loadtxt('qgenout4.txt',dtype=np.int32)
 n,ip,L,eL,U,UU,ell,j,m,z,Q,E0,loss,maxE=data.T
 tgt=target(r,s,mode)
 funcs=r['ht'];sumg=funcs['sumg']
 def put(a,b):
    nonlocal d
    tgt.append(a)
    d=np.ascontiguousarray(np.column_stack((d,b)))
 for zz in range(5):
    put(r["B"]["z"](zz),m*(z==zz));put(-r["B"]["z"](zz),-m*(z==zz))
    put(sumg(zz,3),2*Q*(z==zz))
    put(sumg(zz,1),(n+L)*(z==zz))
    put(sumg(zz,2),2*eL*(z==zz)) # not true? edge counted twice if forced => yes
    put(4*sumg(zz,1)-2*sumg(zz,2),(4*n-2*ip+UU)*(z==zz))
    cg=r['col']['sumg']; bgt=r['col']['B'](zz)
    put(cg(zz,2)-4*cg(zz,1), (maxE-4*L)*(z==zz)*(-1)) if False else None
    put(-cg(zz,2)+4*cg(zz,1), (4*L-maxE)*(z==zz))
    put(-cg(zz,2),(loss-ip)*(z==zz))
    put(12*sumg(zz,1)-6*sumg(zz,2)+4*bgt,3*(4*n-2*ip+UU+2*loss)*(z==zz))
    put(bgt,E0*(z==zz))
    put(cg(zz,1),L*(z==zz))
    put(-cg(zz,1),-n*(z==zz))
    put(3*cg(zz,2)+8*bgt,3*eL*(z==zz))
    put(3*cg(zz,3)+2*(4-zz)*bgt,3*Q*(z==zz))
    put(sumg(zz,1)-cg(zz,1)-bgt,n*(z==zz))
    put(-sumg(zz,1)+cg(zz,1)+bgt,-n*(z==zz))
    put(3*cg(zz,2)+8*bgt-3*sumg(zz,2),-3*ip*(z==zz))
 put(3*r['UU'](3)+8*sum(r['col']['B'](zz) for zz in range(5)),3*(UU+loss))
 put(3*r['U'](3)+8*sum(r['col']['B'](zz) for zz in range(5)),3*(U+UU+loss))
 if 'h'in mode:
    # number of x labels in layers qualifying for incoming facets
    put(sum(funcs['sumg'](zz,4) for zz in range(5)),j)
 m0,b=lp.numpy()
 ids={0,1,2,3,11}
 D=csr_matrix(d.T)
 left=np.zeros((len(tgt),m0.shape[1]))
 rhs=[]
 for i,a in enumerate(tgt):
    rhs.append(a.get(None,0))
    for k,jj in a.items():
        if k!=None:left[i,k]=-jj
 ml=hstack([m0,csr_matrix((len(b),len(data)))])
 le=hstack([left,D]).tocsr()
 ma=vstack([ml,le[sorted(set(range(len(tgt)))-ids)]])
 be=np.r_[b,np.array(rhs)[sorted(set(range(len(tgt)))-ids)]]
 me=le[sorted(ids)]
 eq=np.array(rhs)[sorted(ids)]
 cost=sum(o['N'](k) for k in range(8) for o in (r,s))
 c=np.array([cost.get(k,0) for k in range(ma.shape[1])])
 print('matrix',ma.shape,ma.nnz,flush=True)
 a=linprog(c,A_ub=ma,b_ub=be,A_eq=me,b_eq=eq,method='highs',options={'threads':1})
 print(a.status,a.fun,flush=True)
 if a.status or not display:return a
 v=a.x
 print('m N p D A U up UU I ip J C')
 for k in range(8):
    print(' '.join(f'{r[t](k)(v):5.1f}' for t in 'm N p D A U up UU I ip J C'.split()))
 for i,q in enumerate(v[m0.shape[1]:]):
    if q>1e-6:print('used',round(q,3),data[i,:])
 for aa in funcs['g']:
    if (q:=aa[-1](v))>1e-6:print('label',round(q,3),aa[:-1])
 for aa in r['col']['g']:
    if (q:=aa[-1](v))>1e-6:print('color',round(q,3),aa[:-1])
 for k in ("z5","z5c","z5y","M","z","nfacets"):
    print(k,[(a[2:],round(v[j],2)) for a,j in lp.v.items() if a[:2]==(0,k) and v[j]>1e-6])
 print('Z',[[round(sumg(z,i)(v),1) for i in range(5)] for z in range(5)])
 return a
if __name__=='__main__':task()
