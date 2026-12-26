from seedio import *
def decode_tri(L):
 R=set()
 for w,M in L:
  x,y,z=map(int,str(w))
  for i,j,k in product(range(3),repeat=3):
   if M>>(9*i+3*j+k)&1:
    R.symmetric_difference_update(product([i],[j],[k],(0,x),(0,y),(0,z)))
 return R
def score_tri(R):
 R=list(R)
 C=construct.active_counts(R)
 print(len(R),C,"bad",sum(max(5-i,0)*v for i,v in C.items()))
 for i in range(3):
  S0=(i,3,4,5)
  projections=[(i,S0)]+[(3+3*i+j,tuple(x for x in range(6) if x not in (j,i+3))) for j in range(3)]+[(12+i,(0,1,2,i+3))]
  for k,S in projections:
   R0={project(w,S) for w in R}
   Q=construct.peel(R0)
   if Q:print(k,len(Q),len(R0),end=', ')
 print()
if __name__=="__main__":
 for name in sys.argv[1:]:
  L=json.loads(Path(name).read_text().splitlines()[-1])
  score_tri(decode_tri(L))
