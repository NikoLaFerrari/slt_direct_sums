from stageflow import *
def verify(u,l,r):
 a,b=u
 if any(f in r and not (set(T[f])&center(decode(a))) for f in (5-z for z in l)):return False
 if any(f in l and not (set(T[f])&center(decode(b))) for f in (5-z for z in r)):return False
 return True
def run(cap=3):
 O=[z for z in options()if sum(x.bit_count()for x in z)>=cap]
 V={u:[(v,decode(63&~(v[1]|u[0])))for v in O
    if not u[0]&v[1] and center(decode(63&~(v[1]|u[0]))) and (u[0]|v[1]).bit_count()>=4]for u in O}
 A={(u,v):F for u in O for v,F in V[u]}
 print(len(O),sum(map(len,V.values())),flush=True)
 edges={k:[(k[1],v)for v,H in V[k[1]]if verify(k[1],F,H)] for k,F in A.items()}
 return A,edges
def check(C,A):
 # state (previous, next) around forest F, maps C on true cycle possibilities
 Z=[{5-z for z in A[c]}for c in C]
 while True:
  change=False
  for i,c in enumerate(C):
   a,b=c[0]
   U=center(decode(a));V=center(decode(b))
   x=Z[i]|{j for j in Z[i-1]if not U.intersection(T[j])}
   y=Z[i-1]|{j for j in Z[i]if not V.intersection(T[j])}
   change|= x!=Z[i] or y!=Z[i-1]
   Z[i]=x;Z[i-1]=y
  if not change:break
 if any(set(A[c])&z for c,z in zip(C,Z)):return
 return Z
def show(C,A,Z):
 for c,z in zip(C,Z):
  u,v=c
  print("Req",decode(u[0]),decode(v[1]),"forest",A[c],"cycles",sorted(z))
def walk(n=3,cap=4):
 A,G=run(cap)
 done=Counter()
 def rec(C,todo):
  if len(C)==n:
   if not todo and C[0]in G[C[-1]]:
    done['cycles']+=1
    Z=check(C,A)
    if Z:
     show(C,A,Z);return True
   return
  for c in G[C[-1]]:
   left=todo-set(A[c])
   if len(left)>2*(n-len(C)-1):continue
   if rec(C+[c],left):return True
 for c,F in A.items():
  if F!=(0,1):continue
  if rec([c],set(M)-set(F)):return True
 print('done',done)
if __name__=="__main__":
 for n in (3,4,5):walk(n)

