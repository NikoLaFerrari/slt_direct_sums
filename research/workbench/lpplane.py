import sys, numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from itertools import combinations
from functools import lru_cache
@lru_cache(None)
def bitlist(m):return [i for i in range(32) if (m>>i)&1]
@given if False else lru_cache(None)
def sets(n):return [sum(1<<j for j in c) for c in combinations(range(5),n)]
def sh(s,n):return [q for q in sets(n) if len({v&q for v in s})==1<<n]
@lru_cache(None)
def neigh(x):return sum(1<<(x^1<<i) for i in range(5))
def items(m):
 c=m
 while c:
    if c.bit_count()>=4:
        v=c
        while v:
            x=(v&-v).bit_length()-1
            if (neigh(x)&c).bit_count()<2:break
            v&=v-1
        else:
            s=bitlist(c)
            yield c,sh(s,2),sh(s,3),[(x,(neigh(x)&c).bit_count()) for x in s]
    c=(c-1)&m

def lp(m):
 l=list(items(m))
 rows=[];cols=[];coef=[];index={}
 def add(x,k,a):
    if x not in index:index[x]=len(index)
    rows.append(index[x]);cols.append(k);coef.append(a)
 for k,(s,q,t,degs) in enumerate(l):
    for w in t:add(('I',w),k,1)
    for x,d in degs:
        add(('P',x),k,-min(4,1<<(d-2))/4)
        for g in sets(2):
            v=1 if g not in q else min(2,d-2)/2
            if v:add(('B',x,g),k,-v)
        # If all edges shatter a given triple they are unique, so need d=4.
        for g in sets(3):
            if g in t and d<4:continue
            add(('T',x,g),k,-1)
 A=sp.coo_matrix((coef,(rows,cols)),shape=(len(index),len(l))).tocsr()
 b=np.array([1 if x[0]=='I' else -1 for x in index]);w=np.array([len(q) for s,q,t,d in l])
 out=linprog(w,A_ub=A,b_ub=b,method='highs-ds')
 print(m,len(l),'cost',out.fun,'target',3*len(sh(bitlist(m),2))+6-4*len(sh(bitlist(m),3)))
 if out.success and len(sys.argv)<4:
    print('primal',[(l[k][0],len(l[k][1]),round(float(v),3)) for k,v in enumerate(out.x) if v>1e-6]);print('dual',[(x,round(float(z),3)) for x,z in zip(index,out.ineqlin.marginals) if abs(z)>1e-6])
if __name__=='__main__':
 for m in map(int,sys.argv[1:]):lp(m)
