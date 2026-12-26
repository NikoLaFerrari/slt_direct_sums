from exv3 import *
from scipy.sparse import hstack,vstack,csr_matrix
from scipy.optimize import linprog
from collections import Counter
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options detected.*')
def problem(mode='fwzbhda',func=full10):
 lp,r,s=func(7,0,0,0,mode)
 data=np.loadtxt('qgenout4.txt',dtype=np.int32)
 n,ip,L,eL,U,UU,ell,j,m,z,Q,E0,loss,maxE=data.T
 tgt=target(r,s,mode)
 funcs=r['ht'];sumg=funcs['sumg']
 cg=r['col']['sumg']; B=r['col']['B']
 extra=r['D'](4)-r['A'](4)
 tgs=[]
 def put(a,b,name,eq=False):
    tgs.append((a,b,name))
    if eq:tgs.append((-a,-b,name))
 for k,(a,b) in enumerate(zip(tgt,[np.ones(len(n)),n,ip,m,L,L*0,eL,U,UU,U+UU,-ell,j,z,-Q])):
    if k==5:continue
    tag={0:'m',1:'p',2:'edge',3:'M4',4:'L',6:'eL',7:'up',8:'UU',9:'U',10:'facets',11:'incoming',12:'outgoing',13:'Q'}[k]
    put(a,b,tag,k in {0,1,2,3,11,12})
 # any unmarked support with no edge
 bonus=8*(z==4)+(ip==0)*(1-m)
 put(r['up'](3)-3*r['p'](3)+r['A'](3),bonus,'bonusUp')
 put(r['U'](3)-3*r['N'](3)+r['W'](3),bonus,'bonusU')
 put(r['U'](4)-2*r['N'](4)+r['W'](4)+r['C'](4)+r['ip'](3)-12*r['M'](4)-r['m'](4)+r['M'](4),n*0,'bonus4')
 put(r['up'](4)-2*r['p'](4)+r['A'](4)+r['ip'](3)-12*r['M'](4),1-m-2*m,'bonus4p') if False else None
 put(r['up'](3)-2*r['p'](3)-r['p'](3)+r['A'](3),bonus,'bonusUp2') if False else None
 b2=24*(z==4)-12*(ip>0)*(1-m)
 gap=3*(r['p'](3)-8*r['M'](4))-r['ip'](3)+12*r['M'](4)
 put(3*(r['up'](3)-3*r['p'](3)+r['A'](3))-gap,b2,'bonusHighUp')
 put(3*(r['U'](3)-3*r['N'](3)+r['W'](3))-gap,b2,'bonusHighU')
 for cap in (2,4,8,15):
    put(r['U'](4)-2*r['N'](4)+r['W'](4)+r['C'](4)+cap*(r['ip'](3)-12*r['M'](4)),(1-m)*np.minimum(n,cap),'bonusHigh4')
 # simple aggregate inequalities
 put(3*r['J'](4)+3*r['ip'](4)*(-1)-8*extra,-3*loss,'unused') if False else None
 put(3*r['ip'](4)-3*r['J'](4)+8*extra,3*loss,'J loss')
 put(3*r['UU'](3)+8*extra,3*(UU+loss),'UU loss')
 put(3*r['U'](3)+8*extra,3*(U+UU+loss),'U loss')
 put(12*r['N'](4)-6*r['I'](4)+4*extra,3*(4*n-2*ip+UU+2*loss),'actual')
 put(extra,E0,'extra')
 put(12*r['A'](4)-3*r['J'](4)+8*extra,3*(4*L-maxE),'maxE')
 for zz in range(5):
    zzs=(z==zz)
    put(r["B"]["z"](zz),m*zzs,'z match',True)
    put(sumg(zz,3),2*Q*zzs,'h1')
    put(sumg(zz,1),(n+L)*zzs,'h2')
    put(sumg(zz,2),2*eL*zzs,'h3')
    put(4*sumg(zz,1)-2*sumg(zz,2),(4*n-2*ip+UU)*zzs,'h4')
    bgt=B(zz)
    put(-cg(zz,2)+4*cg(zz,1), (4*L-maxE)*zzs,'color bounds')
    put(-cg(zz,2),(loss-ip)*zzs,'colorE')
    put(12*sumg(zz,1)-6*sumg(zz,2)+4*bgt,3*(4*n-2*ip+UU+2*loss)*zzs,'closs')
    put(bgt,E0*zzs,'cb')
    put(cg(zz,1),L*zzs,'cn+')
    put(-cg(zz,1),-n*zzs,'cn-')
    put(3*cg(zz,2)+8*bgt,3*eL*zzs,'cJ')
    put(3*cg(zz,3)+2*(4-zz)*bgt,3*Q*zzs,'cQ')
    put(sumg(zz,1)-cg(zz,1)-bgt,n*zzs,'cs',True)
    put(3*cg(zz,2)+8*bgt-3*sumg(zz,2),-3*ip*zzs,'cI')
 put(sum(funcs['sumg'](zz,4) for zz in range(5)),j,'hshatter')
 def mirror(r):
    y=E()
    for a,v in r.items():
        if a==None:y+=v
        else:y+=v*lp.x(0,*lp.V[a][1:])
    return y
 pl=LP()
 def add(row,t):
    e=E()
    for a,v in mirror(row).items():
       if a==None:e+=v
       else:e+=v*pl.x(*lp.V[a][1:])
    if e:pl.le(e,0,*t)
 for row,tag in zip(lp.rows,lp.names):
    if tag[0]==0:add(row,tag[1:])
 start=len(pl.rows)
 co=[]
 for a,b,name in tgs:
    nr=len(pl.rows)
    add(-a,('loc '+name,))
    if len(pl.rows)>nr:co.append(b)
 D=np.ascontiguousarray(np.array(co,dtype=np.int32).T)
 return pl,start,D
def solve(problem,skip=(),select=None,dual=False,verbose=False):
 pl,start,D=problem
 if select is None:
    select=[i for i,t in enumerate(pl.names) if not any(t[0].startswith(s) for s in skip)]
 idx=[a for a in select if a<start]+[a for a in select if a>=start]; n=sum(a<start for a in idx)
 y=[i-start for i in idx[n:]]
 cols=D[:,y]
 ac,bc=pl.numpy()
 a,b=ac[idx,:],bc[idx]
 m=hstack([a,vstack([csr_matrix((n,len(D))),csr_matrix(cols.T)])]).tocsr()
 opt={'threads':1}
 if dual:
    md=-vstack((m.T,-b.reshape(1,-1))).tocsr()
    bt=np.zeros(md.shape[0]);bt[-1]=-1
    r=linprog(np.ones(len(b)),A_ub=md,b_ub=bt,method='highs',options=opt)
    if r.status:print('not solved',r.status); return None
    d={i:a for i,a in zip(idx,r.x) if a>1e-10}
    if verbose:
        print(len(d),Counter(pl.names[i][0] for i in d))
        print([(i,pl.names[i][0],round(v,5)) for i,v in d.items() if i>=start])
    return d
 else:
    c=np.zeros(m.shape[1])
    for i,t in enumerate(pl.V):
        if t[0]=='N':c[i]=1
    r=linprog(c,A_ub=m,b_ub=b,method='highs',options=opt)
    return r.status,r.fun
if __name__=='__main__':
 P=problem()
 print('shape',P[1],P[2].shape,flush=True)
 for skip in [("loc h","loc c","x ","col"),("loc h","loc c","x ","col","loc extra"),("loc h","loc c"),("loc h","loc c","loc extra"),()]:
    print(skip,solve(P,skip),flush=True)
