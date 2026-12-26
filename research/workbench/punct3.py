from quicksolver import *
def trypt(n,k,lim=100000):
 s=Sat()
 V={w:s.var(True) for w in product(range(k),range(n),range(n))}
 s.add(V[0,0,0]);s.add(V[1,0,0])
 for j in range(1,n):s.add(-V[0,j,0])
 N=maskaxes(V)
 for w,x in V.items():
  for i,t in enumerate(N[w]):
   if i==0:
    for a,b in combinations(t,2):s.add(-x,-a,-b)
   if i!=1 or w[1:]!=(0,0):s.add(-x,*t)
 forbid_box(s,V)
 for j in range(2000):
  if s.solve(lim)!=10:
   print("end",n,k,s.status,j,s.elapsed(),flush=True);return
  F=[w for w,v in V.items() if v in s.v]
  z=cut(s,{0:V},2)
  if not z:
   print("FOUND",n,k,len(F),construct.active_counts(F),construct.dimension(F),flush=True)
   Path('respt-'+str(n)+'-'+str(k)+'.json').write_text(json.dumps(F))
   return F
 print('cutoff',s.elapsed())
if __name__=="__main__":
 for n in range(3,6):
  for k in range(3,n+2):
   if trypt(n,k):break

