from abelian import *
import glob
def benchmark():
 for path in glob.glob("multi*.dat"):
  t=time.monotonic();res=Counter();sol=0
  for line in open(path):
   s=Solve(edges(line),4)
   a=s.solve(50,True)
   if a: print('found',line,key(a[0]),flush=True);sol+=1
   res[s.best]+=1
  print(path,round(time.monotonic()-t,2),sol,res,flush=True)
if __name__=="__main__":benchmark()
