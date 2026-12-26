from masktoggle import *
def setup(f='rep-044444-6871.out'):
 H=decode(Path(f).read_text().splitlines()[-1])
 g=({2}if len(H)==105 else set(), {0, 1}, {0}, {0}, {2})
 p=(set(), {0, 2}, {2}, {2}, {3})
 return H,g,p
def table420(f='rep-044444-6871.out'):
 H,g,p=setup(f)
 G=[g,p]
 T={tuple(((x,t.bit_count()%2) if i==0 and x==0 else (x,t&sum(1<<j for j,D in enumerate(G)if x not in D[i]))) for i,x in enumerate(w)) for w in H for t in range(4)}
 return T
def num420(f='rep-044444-6871.out'):
 T=table420(f)
 C=[{v:i for i,v in enumerate(sorted(set(c)))}for c in zip(*T)]
 return {tuple(u[v]for u,v in zip(C,w))for w in T}
def stats():
 T=table420()
 D=maskaxes({w:w for w in T})
 counts=Counter()
 for w,M in D.items():
  x,y,a,b,c=w
  miss=tuple(i for i,N in enumerate(M) if not N)
  assert all(i>1 for i in miss)
  if miss:
   assert not x[0]*y[0]
   counts[bool(x[0]),bool(y[0]),miss]+=1
 print(len(T),counts)
 for w,M in sorted(D.items()):
  x,y,a,b,c=w
  if x==(0,0) and y[0] and not all(M):print(w,[i for i,G in enumerate(M)if not G])
if __name__=="__main__":stats()
