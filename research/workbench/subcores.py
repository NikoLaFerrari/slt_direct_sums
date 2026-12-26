from mincore import *
import glob
def mandatory(R,d):
 B={};D=defaultdict(set)
 for x in R:
  G=kcore(R-{x},d)
  B[x]=len(G)
  for y in R-G:D[y].add(x)
 return B,D
def words(p):
 return set(map(tuple,json.loads(open(p).read())))
def single(R,d,rk):
 B,D=mandatory(R,d);good=[]
 counts=Counter()
 for c in set(frozenset(v)for v in D.values()):
  counts[len(c),construct.dimension(list(c))]+=1
 print("size",len(R),"degrees",construct.active_counts(list(R)),"compulsory",sum(n==0 for n in B.values()),"closures",counts.most_common(6),flush=True)
 cc=Counter()
 for x in R:
  t=sum(bool(any(w[:j]+w[j+1:]==x[:j]+x[j+1:] and w!=x for w in R))for j in range(len(x)))
  cc[t,construct.dimension(list(D[x]))]+=1
 print(cc)
if __name__=="__main__":
 for p in sorted(glob.glob('rank2-*.json'))+['rotor.json']:
  print(p)
  single(words(p),3,2)

