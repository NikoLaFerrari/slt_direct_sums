from quicksolver import *
def split(C=6):
 return tuple((i//2,((i+1)//2)%(C//2))for i in range(C))
def build(q,C=6,fix=True):
 m=Sat();CC=split(C);V=list(product(range(q),repeat=3))
 H={(x,y,*t):m.var(True) for x,y in CC for t in V}
 mindegree(m,H,4)
 for z in H.values():m.phase(-z)
 Y={t:m.any(H[x,y,*t]for x,y in CC) for t in V}
 for z in Y.values():m.phase(-z)
 forbid_box(m,Y);presence(m,Y)
 Ts={'Y':Y};B={}
 # For each pair common at all cycle layers, enforce that the common
 # rows form a forest.
 for i in range(3):
  b={}
  for p in product(range(q),repeat=2):
   line=[p[:i]+(u,)+p[i:]for u in range(q)]
   req=[]
   for x,y in CC:req.append(m.any(H[x,y,*z]for z in line))
   b[p]=-m.any(-v for v in req)
   z=m.var(True);m.add(-z,b[p]);m.add(z,-b[p]);b[p]=z
   for x,y in CC:
    g=[H[x,y,*t]for t in line]
    # If projection absent at another layer, the endpoints of
    # the partial support over this pair require Y degree three.
   m.phase(-z)
  B[i]=b;Ts[i]=b;forbid_box(m,b)
 if fix:
  # A leaf of Y is full at all cycle positions and has two Y
  # neighbors at the fixed initial cycle layer.
  m.add(Y[0,0,0])
  for i in range(1,q):m.add(-Y[0,0,i])
  for x,y in CC:m.add(H[x,y,0,0,0])
  m.add(H[0,0,0,1,0]);m.add(H[0,0,1,0,0])
 return m,H,Ts
def solve(q,C,lim):
 m,H,Ts=build(q,C)
 print(q,C,m.n,m.m,m.elapsed(),flush=True)
 for j in range(2000):
  if m.solve(lim)!=10:
   print('end',j,m.status,m.elapsed(),flush=True)
   return
  u=cut(m,Ts,2)
  ans=sorted(w for w,x in H.items()if x in m.v)
  if not u:
   print('found',q,C,j,len(ans),construct.active_counts(ans),construct.dimension(ans),m.elapsed(),flush=True)
   Path('cy3-'+str(q)+'-'+str(C)+'.json').write_text(json.dumps(ans));return
  if j%50==0:print(j,len(ans),u,m.elapsed(),flush=True)
if __name__=="__main__":
 solve(*map(int,sys.argv[1:]))

