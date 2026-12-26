from cytag import *
def localm(m):
 if m==0:return localW()
 # Three different families of cycles, each full positive row seen at least twice.
 if m<0:return [(i,x,y)for i in range(-m)for x,y in split(2*-m)]
 return [(i,x,y)for i in range(m)for x,y in product(range(m),repeat=2)if x!=i and y!=i]
def run(m,k,mode,timeout):
 A=localm(m);B=localm(k)
 print("S",m,k,mode,construct.dimension(A),construct.dimension(B),flush=True)
 V=[v+w for v,w in product(A,B)]
 sat=Sat();H={w:sat.var(True) for w in V}
 sat.add(*H.values())
 D=maskaxes(H)
 for w,x in H.items():
  g={i for i in [0,3] if 'r'in mode and 0 in w[i+1:i+3]}
  for i,j in combinations(range(6),2):
   if i in g or j in g:continue
   sat.add(-x,*D[w][i],*D[w][j])
  sat.phase(-x)
 Ts={}
 for T in combinations(range(6),4):
  if construct.dimension(A)<=2 and len(set(T)&{0,1,2})==3:continue
  if construct.dimension(B)<=2 and len(set(T)&{3,4,5})==3:continue
  L=table(sat,H,T);Ts[T]=L
  if 'b'in mode:forbid_box(sat,L)
  if 'p'in mode:presence(sat,L)
 print(len(A),len(B),len(V),len(Ts),sat.n,sat.m,flush=True)
 for trial in range(1200):
  if sat.solve(timeout)!=10:
   print("end",sat.status,trial,sat.elapsed(),flush=True);return
  F=[w for w,v in H.items() if v in sat.v]
  z=cut(sat,Ts,2)
  if trial%25==0:print("model",trial,len(F),len(z),sum(z),sat.elapsed(),flush=True)
  if not z:
   print("FOUND",len(F),construct.active_counts(F),construct.dimension(F),flush=True)
   Path('resW2-'+str(m)+'-'+str(k)+mode+'-'+str(trial)+'.json').write_text(json.dumps(F))
   return F
if __name__=="__main__":
 run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))

