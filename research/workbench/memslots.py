from quicksolver import *
import two_tag_construction as tc
import itertools as it
I=range(3)
def req(V):
 A=maskaxes({w:w for w in V})
 needs=[]
 for w,L in A.items():
  if not all(L[2:]):return
  for i in [0,1]:
   if not L[i]:
    J=tuple(j for j in I if w[2+j]==0)
    if not J:return
    needs.append((w,i,J))
 return sorted(needs,key=lambda w:len(w[2]))
def mem(V,needs=None,seed=0):
 if needs is None:needs=req(V)
 assert needs is not None
 m=[{(k,x):7 for k in I for x in set(w[k+2]for w in V)if x}for i in [0,1]]
 for i in [0,1]:
  for w in V:m[i][-1,w[1-i]]=7
 order=needs.copy();random.shuffle(order);order.sort(key=lambda t:len(t[2]))
 for w,i,axes in order:
  changed=[(-1,w[1-i])]+[(k,w[2+k])for k in I if w[2+k]]
  def score(j):return sum(m[i][x]>>j&1 for x in changed)+(random.random()*seed if seed else 0)
  t=min(axes,key=score)
  for x in changed:m[i][x]&=~(1<<t)
 return m
def show(m):
 for j in [0,1]:print(' ',j, '  '.join(''.join(str(m[j][x])for x in sorted(m[j])if x[0]==k)for k in [-1,0,1,2]))
def known(m,x):
 v=0
 for k in I:
  if x[k]:v|=m[k,x[k]]
 return v
def AB(V,m,k):
 J=(0,1,*(2+j for j in I if j!=k))
 T={project(w,J)for w in V}
 A=maskaxes({w:w for w in T})
 out={}
 for w in T:
  X=w[2:2+k]+(0,)+w[2+k:]
  out[w]=[N for i,N in enumerate(A[w]) if i>=2 or ((known(m[i],X)|m[i][-1,w[1-i]])>>k&1)]
 return out
def one(V,m,i,plain=False):
 # index i=0 A and three ordinary
 M,U=m[i],m[1-i]
 T=set()
 for w in V:
  for X in product(*[(0,v)if v else (0,)for v in w[2:]]):
   k=known(U,X)|U[-1,w[i]]
   if all(not(k>>j&1)or X[j]==w[j+2]for j in I):T.add((w[i],*X))
 A=maskaxes({w:w for w in T})
 out={}
 for w,N in A.items():
  X=w[1:]
  P=known(M,X);Q=known(U,X)|U[-1,w[0]]
  L=[]
  if (P|Q)==7 and (sum(not x and not(P>>j&1)for j,x in enumerate(X))<2):L.append(N[0])
  for j in I:
   Y=list(X);Y[j]=0
   R=known(U,Y)|U[-1,w[0]]
   A1=set(N[j+1])
   if not R>>j&1:
    for t in I:
     if Y[t] or j==t or R>>t&1:continue
     for a in range(1,1+max(x[t+1]for x in T)):
      Z=Y.copy();Z[t]=a
      q=(w[0],*Z)
      if q in T:A1.add(q)
   L.append(A1)
  out[w]=L
 return out
def peel(M):
 G=set(M);sizes=[]
 while G:
  V={w for w in G if all(any(v in G for v in ns) for ns in M[w])}
  sizes.append(len(V))
  if len(G)==len(V):break
  G=V
 return G,sizes
def test(V,m,details=False):
 D=[AB(V,m,k)for k in I]+[one(V,m,i)for i in (0,1)]
 c=[peel(A)for A in D]
 if details:
  show(m)
  print(len(V),[len(A)for A in D],[s[:6]for C,s in c])
 return tuple(len(C)for C,s in c)
def check():
 for params in [tc.FOUR_MOVES,tc.TABLE,tc.VARIANT]:
  V=tc.local(params)
  needs=req(V);print('needs',len(needs))
  m=mem(V,needs,1);print(test(V,m,True))
  M=mem(V,[p for p in needs if len(p[2])==1]);print('relax',test(V,M,True))
if __name__=="__main__":check()

