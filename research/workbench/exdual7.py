from free7 import *
from gen_sign import exact
from math import gcd
from functools import reduce
from itertools import chain
def cert(P,skip=(),verbose=False):
 pl,start,D=P
 r=solve(P,skip=skip,dual=True)
 if not r:return None
 w=np.array([r.get(i,0) for i in range(len(pl.rows))])
 multiple=D@w[start:]; idx=np.nonzero(multiple<1e-8)[0]
 print('tight',len(idx),'of',len(D))
 n=len(pl.V)
 for k,i in enumerate(idx):
    for j,d in enumerate(D[i]):
        if d:pl.rows[j+start][n+k]=int(d)
 y=exact(pl,w)
 comb=sum((pl.rows[j]*c for j,c in y),E())
 assert all(w>=0 for w in comb.values()) and comb.get(None,0)>0
 T=dict(y);pw=np.array([T.get(j+start,0) for j in range(len(D.T))],dtype=object)
 u=D@pw;assert u.min()>=0 and min(c for j,c in y)>0
 print(len(y),comb.get(None),max(c for j,c in y))
 nums=list(pw)
 a=reduce(gcd,nums)
 print('gcd',a)
 print([(v//a,pl.names[start+j])for j,v in enumerate(nums) if v])
 print(D[idx][:20])
 if verbose:
    for j,c in y:
        print(j,c,pl.names[j])
 return y
if __name__=='__main__':
 P=get('r','qr3.txt',('loc cut upper',))
 cert(P,verbose=True)

