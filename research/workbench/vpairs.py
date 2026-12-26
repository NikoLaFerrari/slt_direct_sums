from collections import Counter
import sys
sys.path.insert(0,"project/search")
import private_input as pi
from itertools import product,combinations
def pairs(n=164):
 T={w[1:]for w in pi.seed(n)}
 w=(1,1,1,2);p=(0,1,0,2);e=(p,1)
 B={(j,x)for j,c in enumerate(zip(*T))for x in c}
 A={(0,0)}|set(enumerate(w))
 M={(1,1)};Z=A-M;U=sorted(B-A)
 print('optional',U,'required',Z,M)
 I={t:set() for t in T}; out=Counter()
 def flags(S):
  return {t:{j for j,x in enumerate(t)if (j,x) in S}for t in T}
 def core(F,extra):
  return pi.trim(T,{t:(k if len(k)==1 else set())|({1}if extra and t==p else set())for t,k in F.items()},4)[0]
 def test(M,Z):
  V={t:{j for j,x in enumerate(t)if (j,x)in M and all(r==j or (r,y)in Z for r,y in enumerate(t))}for t in T}
  c0=core(V,False);c1=core(V,True)
  return c0,c1
 for b in product((False,True),repeat=len(U)):
  m=M|{x for x,t in zip(U,b)if t};z=B-m
  c0,c1=test(m,z)
  assert c0 or p in c1
  out[len(c0),len(c1),p in c1]+=1
 print(out)
 for k in range(len(U)+1):
  found=False
  for Q in combinations(U,k):
   ans=[]
   for b in product((False,True),repeat=k):
    m=M|{x for x,t in zip(Q,b)if t};z=Z|{x for x,t in zip(Q,b)if not t}
    c,c1=test(m,z)
    if not c and p not in c1:break
    ans.append((b,len(c),len(c1)))
   else:
    print('solution',Q,len(ans),ans[:12]);found=True;break
  if found:break
if __name__=="__main__":pairs()
