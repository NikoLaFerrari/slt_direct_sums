from shift8 import *
def write(name,case):
 p,T,l,m=case
 with open(name,'w')as f:
  def out(*v):
   print(*v,file=f)
  def vec(v):return [len(v),*v]
  def matrix(w):
   out(len(w))
   for t in w:out(*t)
  out(m)
  matrix(p.G)
  matrix(p.K)
  matrix(sorted(p.C))
  out(len(p.Q))
  for q,u in zip(p.Q,p.U):out(*vec(sorted(q)),*vec(sorted(u)))
  out(len(T))
  for (g,k),z in zip(T,l):out(z,*vec(g),*vec(k))
if __name__=="__main__":
 for label in sys.argv[1:]:
  write(label+'.dat',loadcase(label))

