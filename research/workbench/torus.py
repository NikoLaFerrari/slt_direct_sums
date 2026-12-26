from quicksolver import *
import itertools as it
def row(i,n):
 return (i+1)//2%(n//2),i//2
def punct(n,k,r=2,s=2):
 # label 0 shifts step 0--1, label 1 shifts 1--2, etc.
 M=n*r;N=n*s
 bad={((i*r+x)%M,(i*k*s+y)%N)for i in range(n)for x in range(2*r)for y in range(2*s)}
 return [row(i,M)+row(j,N)for i,j in product(range(M),range(N))if(i,j)not in bad]
def use(H,perm0,perm1):
 U=[v+(0,)for v in H]
 L=[tuple(v[i]for i in perm0)for v in U]
 R=[tuple(v[i]for i in perm1)for v in U]
 P=construct.Product(L,R).solve()
 return P
def test(n,k,r,s):
 H=punct(n,k,r,s)
 print(n,k,r,s,len(H),construct.dimension(H),construct.active_counts(H),flush=True)
 if construct.dimension(H)!=2 or min(construct.active_counts(H))<3:return
 for q in it.permutations([0,1,2,3],4):
  if q[0]not in([0,2]if s==2 else[0]):continue
  p=(4,q[1],q[2],q[3],q[0])
  U=use(H,(0,1,2,3,4),p)
  print(p,len(U),len(U.history),U.history[1:3],flush=True)
  if U:
   U.report();break
if __name__=="__main__":
 test(*map(int,sys.argv[1:]))

