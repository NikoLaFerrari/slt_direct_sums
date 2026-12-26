from gproduct import *
import switch_graphs as sw
def H(m):
 C,P=cc.chain(m)
 S=C.union(*P[2:])
 out={(0,0)+w for w in S|set(P[1])}
 for i,a in product(range(2),repeat=2):
  x=tuple( (a+1)*int(i==k)for k in range(2))
  out.update(x+w for w in S|{P[0][i],P[1][a]})
 return out
def two(m):
 F=H(m)
 L=[w+(0,) for w in F]
 R=[(x,y,a,0,0,z)for a,x,y,z in sw.expand(sw.one_switch(),1)]
 P=construct.Product(L,R).solve()
 W={(w,v) for w,v in product(L,R)if not w[v[2][0]]}
 return len(P),len(W),len(W-set(P.pairs())),P.history
for m in [2,3]:
 F=H(m);print(m,len(F),construct.dimension(F),construct.active_counts(list(F)),two(m),flush=True)
 L,R=pack(F);P=construct.Product(L,R).solve()
 W={(w,v)for w,v in product(L,R)if not(w[0]*v[0]or w[1]*v[1])and any(w[:2]+v[:2])}
 print(len(P),len(W),len(W-set(P.pairs())),P.history,flush=True)

