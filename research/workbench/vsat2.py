from vsat import *
from vall import pi
class Slots2(Search):
 def __init__(self,H,P,force=[],zero={0,1},hint="tight",proj=4,zerotest=False,strict=False,ac=True):
  self.H=H;self.P=P;self.zero=zero
  s=self.s=Sat()
  self.c=list(map(set,zip(*H)))
  self.m=Packed(H,proj)
  self.D=[];self.switch=[]
  for w,i in P:
   g={(k,x):s.var(True) for k,c in enumerate(self.c)for x in c}
   self.D.append(g)
   for j,x in enumerate(w):s.add(g[j,x]if j==i else -g[j,x])
   for k in zero:s.add(-g[k,0])
   opt={j:s.var(True)for j in zero if w[j]==0}
   self.switch.append(opt)
   for v in opt.values():s.phase(v)
   if len(opt)>1 and zerotest==1:
    s.add(*(-t for t in opt.values()))
   for (k,x),t in g.items():s.phase(t if hint=='tight'else -t)
   if strict and opt:
    for (k,x),t in g.items():
     if k==i:s.add(t)
  self.caps=s.n;self.T=[]
  for J,T,ids,A,r in self.m.test:
   V={w:[s.var(True) for _ in J]for w in T}
   for w,B in V.items():
    for g in force:
     F=[j for j,(k,x)in enumerate(zip(J,w))if x not in g[k]]
     if len(F)==1:s.add(B[F[0]])
    for (p,l),g,opt in zip(P,self.D,self.switch):
     # If no visible role is displaced, all singletons give extra moves.
     skip=[t for k,t in opt.items()if k in J]
     v=[g[j,x]for j,x in zip(J,w)]
     for i,z in enumerate(v):s.add(*skip,-z,B[i],*v[:i],*v[i+1:])
   self.T.append((J,T,ids,A,V))
  self.cap=s.n
 def get(self):
  opts=[{j for j,t in opt.items() if t in self.s.v} for opt in self.switch]
  self.choices=opts
  self.masks=super().get()
  return [g for g,q in zip(self.masks,opts)if not q]
def checkall(n=164,mode=0,limit=500):
 random.seed(242)
 H=pi.seed(n);G=[]
 if mode&1:
  for t in product(range(2),repeat=3):
   if any(t):
    G.append(tuple({x for x in set(c) if pi.fixed((0,)+t,pi.FIX[n][j][x])}for j,c in enumerate(zip(*H))))
 P=list(remaining(H,G))
 if not mode&2:P=[(w,i)for w,i in P if any(w[:2])]
 E=Slots2(H,P,G,strict=mode&8,zerotest=bool(mode&4))
 print('file',n,mode,len(P),flush=True)
 M=E.solve(limit)
 if M is not None and M is not False:
  path=Path(f'sslotB{mode}-{len(H)}.json')
  path.write_text(json.dumps((sorted(H),[([*w],i,sorted(q))for (w,i),q in zip(P,E.choices)],[[sorted(c)for c in h]for h in G+E.masks])))
  print('success',path,len(H),len(M),flush=True)
if __name__=="__main__":
 for m in sys.argv[2:]:checkall(int(sys.argv[1]),int(m))
