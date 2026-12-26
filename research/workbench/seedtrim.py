from trimseed import *
def minimal(r):
 r=set(r)
 while True:
  opts=list(r);random.shuffle(opts)
  for w in opts:
   t=closure(r-{w})
   if t:
    r=t;break
  else:return r
if __name__=="__main__":
 for p in sys.argv[1:]:
  R=decode(json.loads(Path(p).read_text().splitlines()[-1]))
  V=minimal(R)
  print(p)
  stats(V)
  for a,b in product(range(3),repeat=2):
   P={w[2:] for w in V if w[:2]==(a,b)}
   print((a,b),len(P),sum(0 not in w for w in P),end=' ')
  print()
  if len(R)!=len(V):Path(p[:-6]+'-small.json').write_text(json.dumps(sorted(V)))
