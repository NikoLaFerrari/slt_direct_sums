from quicksolver import *
def local(Y,odd=True):
 H=set()
 for e,ys in Y.items():
  for r in ys:
   t={s+r for s in product((e[0],0),(e[1],0))}
   if odd:H^=t
   else:H.update(t)
 return H
def sizes(H):
 T={}
 for i in range(5):
  U={w[:i]+w[i+1:] for w in H}
  T[i]=len(U),len(construct.peel(U))
 return T
def graph(n):return [(x+1,y+1)for i in range(n)for x,y in [(i,(i-1)%n),(i,i)]]
def cycle(n,a=2,k=1):
 return {(x,y):set(product(((x-1)%n,x%n),((x-1)%n,x%n),((y-1)%n,y%n)))for x,y in graph(n)}
def patterns(n,bits=3):
 # consecutive edges that differ at an input receive consecutive pairs
 edges=graph(n);P={e:[]for e in edges}
 for t in range(bits):
  x=0
  for i,e in enumerate(edges):
   P[e].append(x)
   x+=int((i+t)%2==0)
  for e in edges:
   s=P[e][-1];P[e][-1]=(s%x,(s+1)%x)
 return P
def calc(pattern):return local({e:set(product(*p))for e,p in pattern.items()})
def test(n):
 for p in (cycle(n),):
  H=local(p)
  print(n,len(H),construct.active_counts(list(H)),sizes(H),flush=True)
if __name__=="__main__":
 for n in range(2,11):test(n)

# Scratch interface for two-tag templates and their absent tag moves.
from seedio import decode
def requirements(V):
 return {(i,j):{w for w,N in maskaxes({w:w for w in V}).items() if not N[i] and not w[j+2]}for i in range(2) for j in range(3)}
