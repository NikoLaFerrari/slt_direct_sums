from short6 import *
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import vstack
import scipy
import json
mode=sys.argv[1]
lp,q=restricted(mode)
A,b=lp.numpy()
X=vstack([A.T,-b.reshape(1,-1)]).tocsc()
t=np.zeros(X.shape[0]);t[-1]=1
# Try rounding all coefficients at once
r=milp(np.ones(len(b)),integrality=1,constraints=LinearConstraint(X, t, np.inf),options={'threads':1,'time_limit':45,'mip_rel_gap':0.1,'disp':True})
print(r.status,r.fun)
if r.x is not None:
 y=np.rint(r.x).astype(int).tolist()
 cert=[[i,w] for i,w in enumerate(y) if w]
 agg=sum((lp.rows[i]*w for i,w in cert),E())
 assert min(agg.values())>=0 and agg[None]>0
 print(len(cert),agg[None],max(y))
 for i,w in cert:print(*lp.names[i],w)
 open(f'sixweight{mode}.json','w').write(json.dumps(cert)+'\n')
