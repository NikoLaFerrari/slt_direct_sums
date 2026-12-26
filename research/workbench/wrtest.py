from rooted import *
def readfile(path):
 L=open(path).read().splitlines();a=Graph(json.loads(L[0]))
 W={tuple(w)for w in json.loads(L[-1])}
 return a,W
def analyze(g,W,details=True):
 T=Pair(g,g);Q=T.peel(W,1);P=T.peel(W)
 assert not P and Q==W
 rr=Counter()
 for i in g.ids:
  r={b for a,b in W if a==i}
  if r:rr[len(r),g.rank(r)]+=1
 K={p:W.copy() for p in W}
 for p in W:
  S=T.peel(W-{p},1)
  for y in S:K[y].discard(p)
 violations=Counter()
 for p,S in K.items():
  for i in [0,1]:
   if g.core({w[i]for w in S if w[1-i]==p[1-i]}):
    violations['row']+=1
   elif any(g.core({w[i]for w in S if y in g.E[w[1-i]]})for y in g.vertices if y!=g.root):violations['vertex']+=1
   elif g.core({w[i]for w in S}):violations['global']+=1
 if details:
  print(len(W),rr,violations,Counter(map(len,K.values())))
  for i in g.ids:
   print("%2d"%i,"".join('#' if (i,j)in W else '.'for j in g.ids))
 return violations
if __name__=="__main__":
 for p in sys.argv[1:]:
  try:analyze(*readfile(p))
  except:pass
