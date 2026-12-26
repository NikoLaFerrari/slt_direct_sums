from math import comb
import numpy as np
from scipy.optimize import linprog
from itertools import product
def g(m):return 1+m+comb(m,2)
class LP:
 def __init__(self,m):
    self.m=m
    self.elements=['A%d'%i for i in range(m+1)]+[(i,j,k) for k in range(m+1) for i in range(k+1) for j in range(i,k+1) if i+j>=k]
    self.d={a:i for i,a in enumerate(self.elements)}
    self.U=[];self.ub=[];self.E=[];self.eb=[]
    self.n=len(self.elements)
    self.ones=np.eye(self.n)
    self.A=self.ones[:m+1]
    self.W=np.zeros((m+1,m+1,m+1,self.n))
    for ix,a in enumerate(self.elements):
        if type(a)==str:continue
        i,j,k=a
        self.W[i,j,k,ix]+=.5
        self.W[j,i,k,ix]+=.5
 def le(self,c,d=0):
    self.U.append(c)
    self.ub.append(d)
 def eq(self,c,d=0):
    self.E.append(c)
    self.eb.append(d)
 def base(self,singles=0):
    m=self.m;A=self.A; W=self.W
    self.eq(A[0],1)
    self.le(-A[1],-m*(1 if singles else .5))
    self.le(A[1],m)
    for k in range(m+1):self.eq(W[:,:,k,:].sum(axis=(0,1)),comb(m,k))
    for i in range(m+1):
        self.le(A[i],comb(m,i))
        R=W[i].sum(axis=0)
        self.le(R.sum(axis=0)-A[i]*g(m-i))
        for t in range(m-i+1):
            self.le(R[i+t]-A[i]*min(comb(m-i,t),max(1,comb(m-i,2)) if 2<=t<=m-i-2 else g(m-i)))
            if t==0:continue
            u=m-i-t
            # subfamily with Y projections of weight ≤u
            if singles and u<2:
                self.le(R[i+u+1:].sum(axis=0)-A[i]*(g(m-i)-1-(m-i)*(u>=1)))
            else:
                self.le(R[i+u+1:].sum(axis=0)-A[i]*(g(m-i)-1))
    for k in range(m):
        self.le(sum(comb(m-i,k-i)/comb(m,k)*A[i] for i in range(k+1)),g(k))
 def solve(self,disp=True):
    res=linprog(sum(self.A),A_ub=self.U,b_ub=self.ub,A_eq=self.E,b_eq=self.eb,bounds=(0,None),method='highs',options={'threads':1})
    if not res.success:print(res.message);return
    x=res.x;w=self.W@x;z=self.A@x
    if disp:
        print(self.m,g(self.m),round(res.fun,3),z.round(2))
        print("usage",w.sum(axis=1).round(2))
        print("HH",[(i,round(w[i:,i:].sum()**.5-z[i:].sum(),1)) for i in range(1,len(z))])
        print("overlap",sum(x[self.d[e]]*(sum(e[:2])-e[2]) for e in self.elements if type(e)!=str))
    return res
if __name__=="__main__":
 for m in range(9,12):
    for sing in (0,1):
        L=LP(m);L.base(sing);L.solve()

