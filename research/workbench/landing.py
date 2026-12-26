from collections import Counter, defaultdict
from itertools import product,combinations
import sys
sys.path.insert(0,"project/search")
import private_input as pi
from private_input import moves,omit,trim,seed,flags,project,counters,defects,expanded
import construct

def base(n,q):
 if q==1:
  H=seed(n);A={w:flags(n,(0,1,2,3,4),w) for w in H}
 else:
  H=expanded(n,q)
  H={tuple(0 if i<2 and x==(0,()) else x for i,x in enumerate(w))for w in H}
  A={w:set()for w in H}
 return H,defects(H,A)

def data(n,q,r,j):
 H,D=base(n,q)
 k=5-j
 b=lambda w:(w[k],w[4])
 keep={b(w)for w in H if w[r]==0}
 L={b(w)for w in H if w[1-r]==0 and w[r]}
 single={b(w)for w,i in D if i==j and w[r]}
 double={b(w)for w,i in D if i==j and not w[r] and not w[1-r]}
 return list(map(len,(L,single,double,single&keep,L-keep,(L-keep)-single)))
def test():
 for n,q in product((156,164),(1,2,3)):
  print(n,q)
  for r,j in product((0,1),(2,3)):
   print(r,j,*data(n,q,r,j))
if __name__=="__main__":test()

