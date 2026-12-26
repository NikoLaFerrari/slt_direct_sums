from stagering import *
def decode(z):return tuple(j for j in M if z>>j&1)
def enc(A):return sum(1<<j for j in A)
def options():
 # direction code at edge i R from stage i to i+1. L from i+1 to i. Stage i newly killed when not covered by L_i or R_(i-1).
 S=[v for v in range(64)if center(decode(v))]
 return [(r,l)for r,l in product(S,repeat=2)if not r&l]
def candidates(n,cap=4):
 O=[z for z in options()if sum(x.bit_count()for x in z)>=cap]
 V={u:[(v,decode(63&~(v[1]|u[0])))for v in O
    if not u[0]&v[1] and center(decode(63&~(v[1]|u[0]))) and (u[0]|v[1]).bit_count()>=4]for u in O}
 print(len(O),sum(map(len,V.values())),flush=True)
 def cand(U,D):
  for v,F in V[U[-1]]:
   if len(U)==n:
    if v!=U[0]or set().union(*D,F)!=set(M):continue
    print('found',D+[F],[(decode(re),decode(le))for re,le in U]);return True
   if set(M)-set().union(*D,F)and len(set(M)-set().union(*D,F))>2*(n-len(U)):continue
   if cand(U+[v],D+[F]):return True
 for u in O:
  if cand([u],[]):return 
if __name__=="__main__":
 for n in (3,4,5):candidates(n)

