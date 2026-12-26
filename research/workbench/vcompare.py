from vslots import *
def both():
 for p in ['ap7v0-44334-68129.out','ap7v1-44334-54678.out']:
  H=private(p);G=repairgroups(H);print(len(H),G)
  for x,y,z in product(range(1,4),repeat=3):
   v=sum(1<<(3*a+b)for i,j,a,b,k in H if (x,y,z)==(i,j,k))
   if v:print(100*x+10*y+z,v)
  print("ports",sorted(ports(H,3)))
  if len(H)==156:T=compress(expand(H,G))
  else:
   P=sorted(ports(H,3));V=[1,2,2,2,3,4];D=bitmaps(H,P,V,list(portdata(H,P)));T=generate(H,D,V);print(D)
  yield H,T

def trimmed(T):
 A=maskaxes({w:w for w in T})
 R=[w for w in A if any(not x for x in A[w])]
 sizes=Counter()
 for w in R:
  removed={w};Q=[w]
  for t in Q:
   for j,N in enumerate(A[t]):
    for r in N:
     if r not in removed and j in moves(r,3) and all(v in removed for v in A[r][j]):Q.append(r);removed.add(r)
  sizes[len(T)-len(Q)]+=1
 print('trim',sizes,flush=True)
def lower(T):
 for i in [0,1]:
  J=(i,2,3,4);W={project(w,J)for w in T};F={(project(w,J),k-1)for w,k in ports(T,6) if w[i]!=0};low={((0,)+w[1:],k)for w,k in F}
  for L in [F,F|low]:
   K,h=peelcase(T,J,lambda J,w,i:(w,i)in L);print(i,len(W),len(F),len(L),len(K),h[:10],flush=True)
if __name__=="__main__":
 for H,T in both():
  checkprivate(T);lower(T);trimmed(T)
