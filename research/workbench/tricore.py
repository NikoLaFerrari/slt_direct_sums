from collections import Counter
import random,itertools
def sub(C):
 while C:
  M=[Counter(w[i]for w in C)for i in range(3)]
  A={w for w in C if all(M[i][w[i]]>=2 for i in range(3))}
  if len(A)==len(C):break
  C=A
 return C
def defect(C,q):
 R={}
 for x,y,z in C:
  a=(1<<x)^(1<<(q+y))^(1<<(q*2+z))
  while a:
   k=a.bit_length()
   if k not in R:R[k]=a;break
   a^=R[k]
 return len(C)-len(R)
def minimal(q,xor=False):
 C={(i,j,(i^j)if xor else(i-j)%q)for i,j in itertools.product(range(q),repeat=2)}
 L=list(C);random.shuffle(L)
 for r in L:
  if r in C and (A:=sub(C-{r})):C=A
 return C
if __name__=="__main__":
 for q in (4,5,6,7,8,9,10,11,12,16,17):
  hist=Counter()
  for i in range(1000):
   C=minimal(q)
   d=defect(C,q);hist[d]+=1
   if d==0:print("found",q,len(C),sorted(C),flush=True);break
  print(q,hist,flush=True)

