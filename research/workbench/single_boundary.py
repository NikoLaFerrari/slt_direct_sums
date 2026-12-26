from quicksolver import *
def trypt(a,b,c,lim=8000):
 s=Sat()
 V={w:s.var(True) for w in product(range(a),range(b),range(c))}
 s.add(V[0,0,0]);s.add(V[1,0,0]);s.add(V[0,0,1])
 for j in range(1,b):s.add(-V[0,j,0])
 N=maskaxes(V)
 for w,x in V.items():
  for i,t in enumerate(N[w]):
   if i!=1 or w!=(0,0,0):s.add(-x,*t)
 forbid_box(s,V)
 for j in range(180):
  if s.solve(lim)!=10:
   print("end",a,b,c,s.status,j,s.elapsed(),flush=True);return
  F=[w for w,v in V.items() if v in s.v]
  z=cut(s,{0:V},2)
  if not z:
   print("single boundary",a,b,c,len(F),F,flush=True)
   return F
 print('cutoff',a,b,c,s.elapsed())
if __name__=="__main__":
 for a,b,c in [(3,3,3),(3,4,3),(3,3,4),(4,4,4),(4,5,4),(5,5,5)]:
  if trypt(a,b,c):break
