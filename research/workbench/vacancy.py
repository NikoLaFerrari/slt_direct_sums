from vcompare import *
def vacant(T):
 for i in [0,1]:
  j=1-i
  for k in [2,3]:
   other=5-k
   U=defaultdict(set)
   for w in T:U[w[other],w[4]].add((w[i],w[j],w[k]))
   all0=Counter((0 in set(x for x,y,a in W),0 in set(y for x,y,a in W)) for W in U.values())
   print(i,k,all0)
   cases=Counter()
   for w,p in ports(T,6):
    if p==k and w[i]:
     W=U[w[other],w[4]]
     cases[0 in set(x for x,y,a in W),len(set(a for x,y,a in W if x==0))]+=1
   print(cases)
if __name__=="__main__":
 for H,T in both():vacant(T)
