import sys
sys.path.insert(0,"project/search")
import choice_cubes as cc,construct
from itertools import product,combinations,permutations
from collections import Counter
def table(m=2,s=0,labels=2):
 C,Q=cc.chain(m)
 l=1-s
 def bodies(i,a):
  return C|({Q[s][i],Q[l][a]} if i>=0 else set(Q[l]))
 H={(0,0)+w for w in bodies(-1,-1)}
 for i,a in product(range(2),repeat=2):
  x=tuple((a+1)*int(i==k)for k in range(2))
  H.update(x+w for w in bodies(i,a))
 return H
def pack(H,j=0):
 L=[w[:2]+(w[2+j],)+w[2:2+j]+w[3+j:]+(0,0)for w in H]
 R=[w[:3]+(0,0)+w[3:5]for w in L]
 return L,R
def run():
 for s in (0,1):
  H=table(s=s)
  print(s,len(H),construct.dimension(H),construct.active_counts(list(H)),flush=True)
  for j in [0]:
   L,R=pack(H,j)
   S=construct.Product(L,R).solve()
   print(len(S),S.history[:15],S.history[-6:],flush=True)
   if S:S.report()
if __name__=="__main__":run()
