from trycy import *
def localW():
 return sorted((v[0][1],v[1],v[2]) for v in construct.wang() if v[0][0]==(0,1))
def tryW(q,lim,mode,xmode='J'):
 Y=readY(q) if q[0]!='u' else list(product(range(int(q[1])),repeat=3))
 X=localW() if xmode=='J' else readX(xmode)
 n=len(X[0]);m=3
 sat=Sat();H={a+b:sat.var(True) for a,b in product(X,Y)}
 for v in H.values():sat.phase(-v)
 if 'm'in mode:
  for a in X:sat.add(*(H[a+b]for b in Y))
  if q[0]!='u':
   for b in Y:sat.add(*(H[a+b]for a in X))
 else:sat.add(*H.values())
 if xmode!='J':mindegree(sat,H,5)
 else:
  A=maskaxes(H)
  for w,v in H.items():
   V=A[w]
   for L,K in combinations(V[1:],2):
    sat.add(-v,*L,*K)
   if (w[1] and w[2])and 'p'in mode:
    for L in V[1:]:
     sat.add(-v,*L,*V[0])
 Ts={}
 if q[0]=='u' and 'g'in mode:
  Z=table(sat,H,range(n,n+3));Ts[(n,n+1,n+2)]=Z
  forbid_box(sat,Z);presence(sat,Z)
  # Use a first exposed Y triangle as a symmetry choice.
  sat.add(Z[(0,0,0)])
  for t in range(1,int(q[1])):sat.add(-Z[(0,0,t)])
 for a in ([1,2]if q[0]=='u' and 'g'not in mode else [2]):
  for P,Q in product(combinations(range(n),a),combinations(range(n,n+m),4-a)):
   T=table(sat,H,P+Q)
   Ts[P+Q]=T
   if 'b'in mode:forbid_box(sat,T)
   if 's'in mode:presence(sat,T)
 print(q,xmode,mode,len(H),sum(map(len,Ts.values())),len(Ts),sat.n,sat.m,sat.elapsed(),flush=True)
 for trial in range(3000):
  if sat.solve(lim)!=10:
   print("end",sat.status,trial,sat.elapsed(),flush=True);return
  F=[w for w,v in H.items()if v in sat.v]
  z=cut(sat,Ts,2)
  if trial%30==0:print("model",trial,len(F),len(z),sum(z),sat.elapsed(),flush=True)
  if not z:
   print("FOUND",len(F),construct.active_counts(F),construct.dimension(F),flush=True)
   Path('resW-'+xmode+'-'+q+mode+'-'+str(trial)+'.json').write_text(json.dumps(F))
   return F
if __name__=="__main__":
 tryW(sys.argv[1],int(sys.argv[2]),*sys.argv[3:])

