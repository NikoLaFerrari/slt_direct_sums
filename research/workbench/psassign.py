from pspectrum import *
from parity_spectrum import inflate
D=pickle.load(open("pspecmpta.pkl","rb"))
def balanced(W):
 n=len(W[0])
 for k in range(2,n+1):
  for I in combinations(range(n),k):
   vals={tuple(w[j] for j in I) for w in W}
   for zz in product(range(3),repeat=k):
    outer=[w for w in vals if all(v!=s for v,s in zip(w,zz))]
    if any(len({v[i] for v in outer})<2 for i in range(k)):continue
    for ss in product(range(2),repeat=k-1):
     F=tuple((a+1+b)%3 for a,b in zip(zz,(0,)+ss))
     r={sum(int(v==f) for v,f in zip(w,F)) for w in outer}
     if len(r)==1:yield I,zz,F,outer
def examples():
 yield from (v for k,v in D.items())
 yield from (w for z in range(3) if len(w:=inflate(example(),2,z))<96)
for w in examples():
 x=list(balanced(w));print(len(w),len(x),Counter(len(t[0]) for t in x),x[:1])
