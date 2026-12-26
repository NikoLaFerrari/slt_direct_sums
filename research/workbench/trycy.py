from subcores import *
from cy3 import *
def readX(p):
 if p=='wang':return sorted(construct.wang())
 if p.startswith('w'):
  l=int(p[1:]);return sorted(w for w in construct.wang()if max(w[0][0])<l)
 if p=='rot':return sorted(words('rotor.json'))
 if p.endswith('.json'):return sorted(words(p))
 return sorted(words(glob.glob('rank2-'+p+'-*.json')[0]))
def readY(q):
 if q.endswith('.json'):return sorted(words(q))
 return sorted({w[2:] for w in words("cy3-"+str(q)+"-6.json")})
def deg(R):
 return {w:sum(map(bool,L))for w,L in maskaxes({w:w for w in R}).items()}
def check(X,Y,lim,mode,name):
 n=len(X[0]);m=len(Y[0])
 sat=Sat()
 H={a+b:sat.var(True) for a,b in product(X,Y)}
 if 'm'in mode:
  for a in X:sat.add(*(H[a+b]for b in Y))
  for b in Y:sat.add(*(H[a+b]for a in X))
 else:sat.add(*H.values())
 mindegree(sat,H,5)
 for x in H.values():sat.phase(-x)
 Ts={};tot=0
 for P,Q in product(combinations(range(n),2),combinations(range(n,n+m),2)):
  T=table(sat,H,P+Q)
  Ts[P+Q]=T;tot+=len(T)
  if 'b'in mode:forbid_box(sat,T)
 print(name,len(H),tot,len(Ts),sat.n,sat.m,sat.elapsed(),flush=True)
 for trial in range(500):
  if sat.solve(lim)!=10:
   print("end",sat.status,trial,sat.elapsed(),flush=True);return
  F=[w for w,v in H.items()if v in sat.v]
  z=cut(sat,Ts,1)
  if trial%10==0:print("model",trial,len(F),len(z),sum(z),sat.elapsed(),flush=True)
  if not z:
   print("FOUND",len(F),construct.active_counts(F),construct.dimension(F),flush=True)
   Path('rescy-'+name+'-'+str(trial)+'.json').write_text(json.dumps(F))
   return F
if __name__=="__main__":
 for x in sys.argv[4:]:
  q=sys.argv[1]
  X,Y=readX(x),readY(q)
  check(X,Y,int(sys.argv[2]),sys.argv[3],x+"-"+q)

