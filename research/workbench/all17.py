from pair17 import *
def cases():
 for c,p in ((0,0),(1,0),(1,1)):
  for t in range(3-p,9-c-p):
   b=8-c-p-t
   if b<=4:yield ((t,0,b,0,p),(t,0,b,0,c))
def trial(modes):
 for s,r in cases():
  print(s[0],s[2],s[-1],r[-1],end='  ',flush=True)
  for m in modes:
   lp,q,v=build(s,r,m)
   print(lp.solve().status,end=' ',flush=True)
  print(flush=True)
if __name__=='__main__':trial(sys.argv[1:])
