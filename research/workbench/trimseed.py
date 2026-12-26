from seedio import *
def closure(r):
 r=set(r)
 while r:
  n=len(r)
  for i in range(5):
   d=Counter(w[:i]+w[i+1:] for w in r)
   r={w for w in r if (i<2 and 0 in w[2:]) or d[w[:i]+w[i+1:]]>=2}
  if len(r)==n:break
 return r
def trim(r,d=3):
 if not r:return None
 h=next(construct.projections(r,4),None)
 if not h:return r
 if not d:return None
 S,c=h
 c=mini(c,1)
 for w in c:
  p=closure(v for v in r if project(v,S)!=w)
  if p:
   y=trim(p,d-1)
   if y:return y
def test(path):
 L=Path(path).read_text().splitlines()
 for k,a in reversed(list(enumerate(L))):
  r=decode(json.loads(a));R=trim(r,3)
  if R:
   print("FOUND",path,k,flush=True)
   stats(R)
   Path('seed-found.json').write_text(json.dumps(sorted(R)))
   return True
 return False
if __name__=="__main__":
 for p in sys.argv[1:]:
  if test(p):break
