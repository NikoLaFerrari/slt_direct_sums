from twoswitch import *
from itertools import permutations
def build(a,x,b,y,z,mode):
 s=Sat()
 H={w:s.var(True) for w in product(range(a),range(x),range(b),range(y),range(z))}
 enforce(s,H,5)
 # symmetry break: z=0 with singleton x0, a0; by=01, z=1 repeat
 if 'n' not in mode:
  for v in [H[0,0,0,1,0],H[0,0,0,1,1],H[0,1,0,1,0],H[1,1,0,1,0]]:s.add(v)
  for w,v in H.items():
   if w[4]==0 and w[1]==0 and w[0]!=0:s.add(-v)
 if 's'in mode:
  for w,v in H.items():s.add(-v,H[w[2:4]+w[:2]+w[-1:]])
 if 's'not in mode and 't'in mode:
  for w,v in H.items():s.add(-v,H[w[2:4]+w[:2]+(((w[4]+z//2)%z),)])
 for i in [0,2,4]if 'f'in mode else[4]:
  for k in range((a,x,b,y,z)[i]):
   s.add(*(v for w,v in H.items()if w[i]==k))
 K=(0,1,2,3)
 T=[(0,1,4),(2,3,4),K] if 'r' not in mode else [T for T in combinations(range(5),4)]
 D={P:table(s,H,P)for P in T}
 for P,U in D.items():
  for v in U.values():s.phase(-v)
  if 'h'in mode and len(P)==4:continue
  if 'b'in mode:forbid_box(s,U)
  if 'p'in mode:presence(s,U)
  if 'c'in mode and len(P)==3:
   # If a nonempty subgraph on tags and one ordinary variable
   # at fixed z has cycle rank one, the cycle must appear in all
   # fibers touching its component. This gives a 4-core.
   for r in range(z):
    n=(a if P[0]==0 else b)
    m=(x if P[0]==0 else y)
    for i in range(n):
     s.add(*(v for w,v in U.items() if w[2]==r and w[0]!=i))
    if m==3:
     for i in range(n):
      for j in range(i+1,n):
       F=[v for w,v in U.items() if w[2]==r and w[0]!=i and w[0]!=j]
       for w,v in U.items():
        if w[2]==r and w[0]in[i,j]:s.add(v,*F)
 return s,H,D
def full(a,x,b,y,z,mode="",lim=20000):
 st=time.monotonic()
 s,H,D=build(a,x,b,y,z,mode)
 name=''.join(map(str,(a,x,b,y,z)))+mode
 print('start',name,s.n,s.m,s.elapsed(),flush=True)
 for j in range(1200):
  if s.solve(lim)!=10:
   print('end',name,j,s.status,s.elapsed(),flush=True)
   break
  O=sorted(D.items(),key=lambda i:len(i[0]))
  bad=[]
  for P,U in O:
   V={w for w,v in U.items() if v in s.v}
   C=construct.peel(V)
   if C:
    bad.append(len(C))
    for k in range(6 if len(P)==3 else 2):
     W=mini(C,1)
     s.add(*(-U[w]for w in W))
  if not bad:
   G=[w for w,v in H.items() if v in s.v]
   print('found',name,len(G),construct.active_counts(list(G)),s.elapsed(),construct.dimension(G),flush=True)
   Path('full'+name+'.json').write_text(json.dumps(sorted(G)))
   return G
  if j%15==0:print('step',name,j,bad,s.elapsed(),flush=True)
  if time.monotonic()-st>100:break
if __name__=="__main__":
 for dim in sys.argv[2:]:
  full(*map(int,dim),mode=sys.argv[1])
