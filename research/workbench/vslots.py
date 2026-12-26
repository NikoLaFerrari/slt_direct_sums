from vprivate import *
def repairgroups(H):
 m=Packed(H);P=sorted(ports(H,3));B=list(portdata(H,P));opts,fn=groupsolve(H)
 for k in range(1,len(P)+1):
  t=next(fn((1<<len(P))-1,k,0),None)
  if t is not None:break
 return [opts[x][1] for x in t]
def remaining(H,G):
 N=maskaxes({w:w for w in H})
 for w,i in sorted(ports(H,6)):
  if any(w[i] not in g[i] and all(w[j] in g[j]for j in range(5) if i!=j)for g in G):continue
  yield w,i
def peelcase(H,J,free):
 T={project(w,J) for w in H}
 A=maskaxes({w:w for w in T})
 F={w:[v for i,v in enumerate(ns)if not free(J,w,i)]for w,ns in A.items()}
 R=T;sizes=[len(R)]
 while R:
  L={w for w in R if all(any(v in R for v in ns) for ns in F[w])}
  if len(R)==len(L):break
  sizes.append(len(L));R=L
 return R,sizes
Jall=list(combinations(range(5),4))
def ideals(H,G,P,q,mode):
 B=list(portdata(H,P))
 def free(J,w,i):
  j=J[i]
  for g in G:
   if w[i]not in g[j] and all(x in g[k] for k,x in zip(J,w) if k!=j):return True
  # Additional mandatory moves on projections where the displaced slot
  # is not retained. If the assigned letter is zero, other projection
  # issues can be investigated afterwards.
  moves=[0,0]
  for (v,c),p,g in zip(P,q,B):
   if mode in (0,1) and c!=j:continue
   if mode==0:
    if tuple(w)!=project(v,J):continue
   else:
    if w[i] in g[j] or not all(x in g[k]for k,x in zip(J,w)if k!=j):continue
   if p not in J:return True
   moves[p]+=1
  if mode<3:return False
  if max(moves)>1:return True
  if mode>3 and 0 in J and 1 in J and w[:2]==(0,0)and all(moves):return True
  return False
 return [peelcase(H,J,free)for J in Jall]
def choices(P):
 return list(product(*[tuple(j for j in [0,1]if w[j]==0)for w,i in P]))
def test(H=None):
 if H is None:H=private()
 G=repairgroups(H);P=list(remaining(H,G))
 print(len(H),len(G),len(P),len(choices(P)))
 print(P)
 for b in range(5):
  c=Counter()
  for q in choices(P):
   M=ideals(H,G,P,q,b);d=tuple(len(K)for K,x in M);c[d]+=1
  print(b,c)
if __name__=="__main__":test()

