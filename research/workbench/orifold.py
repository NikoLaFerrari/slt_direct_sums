from pathlib import Path
src=Path('portfold.py').read_text()
i=src.index('class Net:')
j=src.index(' def new',i)
s=src[:i]+r'''def inv(p):return tuple(p.index(i)for i in range(len(p)))
def loadall(path):
 for row in open(path):
  yield [(int(w[0]),tuple(map(int,w[1:])))for w in row.split()]
def arrows(steps):
 return sum(([row,(row[1][row[0]],inv(row[1]))] for row in steps),[])
class Net:
 def __init__(self,C):
  self.C=C;self.n=len(C[0][1]);self.V=list(range(self.n))
  self.E=[[-1]*len(C) for x in self.V]
  for j,(a,p) in enumerate(C):
   for t,y in enumerate(p):
    if t!=a:self.E[t][j]=y
 def enforce(self):
  for j,(a,p) in enumerate(self.C):
   if self.E[a][j]==p[a]:raise Conflict
''' +src[j:]
s=s.replace('self.E.append([-1]*5)','self.E.append([-1]*len(self.C))')
s=s.replace('for w in range(5):','for w in range(len(self.C)):').replace('self.C[w][k]','self.C[w][1][k]')
s=s.replace('E[y][w]=x','E[y][w^1]=x')
s=s.replace('for j in range(5):\n   if root(E[j][j])==j:raise Conflict','''for j,(a,p) in enumerate(self.C):
   if E[a][j]!=-1 and root(E[a][j])==p[a]:raise Conflict''')
i=s.index(' def complete(');j=s.index('def test(',i)
s=s[:i]+r'''def valid(C,R,U,j):
 l0=(tuple(i for i in U if i!=j),j);seen={l0};L=[l0]
 for T,k in L:
  for w,a in C:
   if w in T:continue
   v=tuple(sorted(a[i]for i in T)),a[k]
   if w==k and tuple(sorted(T+(k,))) in R and tuple(sorted(v[0]+(v[1],))) in R:return False
   if v not in seen:
    seen.add(v);L.append(v)
 return True
'''+s[j:]
s=s.replace('len(c[0])','len(c[0][1])')
i=s.index('def orbit(')
s=s[:i]+r'''def forced(c,limit=200,verbose=False):
 n=len(c[0][1]);R=set(combinations(range(n),4));sizes=[]
 while R:
  new=set()
  for U in R:
   for j in U:
    if valid(c,R,U,j):
     b=Net(c)
     try:b.guard([(U,j,R)],limit)
     except Conflict:
      if verbose:print('fold',U,j,flush=True)
      continue
     break
   else:new.add(U)
  sizes.append(len(new))
  if verbose:print(sizes,sorted(new),flush=True)
  if len(new)==len(R):return R,sizes
  R=new
 return R,sizes
def canon(Z):
 import itertools
 n=len(Z[0][1]);L=[]
 for r in itertools.permutations(range(5)):
  for l in itertools.permutations(range(5,n)):
   s=r+l;u=[]
   for a,p in Z:
    r0=s.index(a);q=tuple(s.index(p[j]) for j in s)
    u.append(min((r0,q),(q[r0],inv(q))))
   L.append(tuple(sorted(u)))
 return min(L)
if __name__=="__main__":
 for p in sys.argv[1:]:
  L=set(map(canon,loadall(p)))
  print(p,len(L))
  for c in sorted(L):
   C=arrows(c)
   try:R,v=forced(C)
   except Overflow:R,v=[],'overflow'
   print(' '.join(str(a)+''.join(map(str,p))for a,p in c),v,flush=True)
   if not R:
    res=test(C,5000,200)
    print(res[1:],flush=True)
    if res[0]:print('passed',res[0][0].sizes())
'''
Path('orient.py').write_text(s)
