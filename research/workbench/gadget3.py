from collections import Counter,defaultdict
from itertools import product,combinations,permutations
from ast import literal_eval
def cases():
 for line in open("branchtri.log"):
  if "nullity 0 " in line:
   yield int(line.split()[1]),literal_eval(line[line.index('['):])
def flat(P):
 D=defaultdict(set)
 for x in P:
  for i,t in enumerate(x):D[i,t].add(x)
 return D
def graph(P):
 D=flat(P)
 return {x:set.union(*(D[i,t] if len(D[i,t])==2 else set() for i,t in enumerate(x)))-{x}for x in P}
def connex(V,G):
 R=set(V)
 if not R:return True
 a=R.pop();Q=[a]
 for x in Q:
  z=G[x]&R;R-=z;Q+=z
 return not R
def ports(P):
 D=flat(P)
 return [x for x in P if all(len(D[i,t])==2 for i,t in enumerate(x))]
def test(P):
 G=graph(P);V=set(P[2:]);U=ports(P)
 print(len(P),Counter(map(len,flat(P).values())),len(U),connex(V,G),max(sum(y in V for y in G[x])for x in V))
 for a,b in combinations(U,2):
  if any(x==y for x,y in zip(a,b)):continue
  if connex(V-{a,b},G):
   print("OK",a,b);return a,b
if __name__=="__main__":
 for n,P in cases():
  print(n,end=' ');test(P)
