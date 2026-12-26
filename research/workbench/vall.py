from vcompare import *
import sys
sys.path.insert(0,"project/search")
import private_input as pi
def showone(n):
 R=pi.seed(n);F={w:pi.flags(n,pi.COLS,w)for w in R};P=sorted(pi.defects(R,F))
 m=Packed(R)
 A=0
 for J,T,ids,adj,off in m.test:
  for w in T:
   for j in pi.flags(n,J,w):A|=1<<(off+4*ids[w]+j)
 print(n,len(P))
 for w,k in P:
  if not any(w[:2]):continue
  options=list(settings(R,(w,k)))
  valid=[g for g in options if m.valid(A|m.aut(g))]
  print(''.join(map(str,w)),k,len(valid),len(options),end=" / ",flush=True)
 print()
if __name__=="__main__":
 for n in pi.FIX:showone(n)
