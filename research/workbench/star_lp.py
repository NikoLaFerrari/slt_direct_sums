from satinspect import *
from scipy.optimize import linprog
import numpy as np
import sys
for m in map(int,sys.argv[1:]):
 S=legal(m);L=list(bits(m));M=[];c=[]
 for x,y,z in S:
    nb=neighbors(x)
    M.append([0 if v not in nb else 2**min(2,len(nb[v])-2) for v in L]);c.append(z.bit_count())
 res=linprog([-4]*len(L),M,c)
 print(m,-res.fun,list(zip(L,res.x.round(2).tolist())))
