from quicksolver import *
def decode(data):
 a,b,L=data
 r=set()
 for t,graph in L:
  x,y,z=map(int,str(t))
  for i,j in product(range(a),range(b)):
   if graph & (1<<(i*b+j)):
    for u,v,w in product((x,0),(y,0),(z,0)):
     row=i,j,u,v,w
     if row in r:r.remove(row)
     else:r.add(row)
 return r
def stats(r,verbose=0):
 assert r
 blocked=[]
 for i in range(5):
  d=Counter(w[:i]+w[i+1:] for w in r)
  R=[w for w in r if d[w[:i]+w[i+1:]]==1]
  assert all(i<2 and min(w[2:])==0 for w in R)
  blocked.append(Counter(sum(x!=0 for x in w[2:]) for w in R))
 print('n',len(r),'deficiency',blocked[:2],'rank',construct.dimension(r))
 for i in range(5):
  t={w[:i]+w[i+1:] for w in r}
  c=construct.peel(t)
  print('omit',i,len(c),len(t))
  if verbose and c:print(sorted(c))
if __name__=="__main__":
 for p in sys.argv[1:]:
  try:d=json.loads(Path(p).read_text().strip().splitlines()[-1])
  except ValueError:continue
  stats(decode(d))
