from vschedule import *
from maskfind import Search
class SlotSearch(Search):
 def __init__(self,H,P,force=[],zero={0,1},hint="tight",proj=4,zerotest=False,strict=False):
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
     if (k==i or x!=w[k])and not(k<2 and x==0):s.add(t)
  self.caps=s.n;self.T=[]
  for J,T,ids,A,r in self.m.test:
   V={w:[s.var(True) for _ in J]for w in T}
   for w,B in V.items():
    for g in force:
     F=[j for j,(k,x)in enumerate(zip(J,w))if x not in g[k]]
     if len(F)==1:s.add(B[F[0]])
    for (p,l),g,opt in zip(P,self.D,self.switch):
     v=[g[j,x]for j,x in zip(J,w)]
     for i,z in enumerate(v):s.add(*opt.values(),-z,B[i],*v[:i],*v[i+1:])
     for j,t in opt.items():
      if j not in J and l in J and all(k==l or p[k]==x or (k in zero and x==0) for k,x in zip(J,w)):
       s.add(-t,B[J.index(l)],*(f for k,f in opt.items()if k!=j))
   self.T.append((J,T,ids,A,V))
  self.cap=s.n
 def get(self):
  opts=[{j for j,t in opt.items() if t in self.s.v} for opt in self.switch]
  self.choices=opts
  return [g for g,q in zip(super().get(),opts)if not q]
def checkall(path,mode=0,limit=1000):
 random.seed(242)
 H=private(path);G=repairgroups(H) if mode&1 else []
 P=list(remaining(H,G))
 if not mode&2:P=[(w,i)for w,i in P if any(w[:2])]
 E=SlotSearch(H,P,G,strict=mode&8,zerotest=bool(mode&4))
 print('file',path,mode,flush=True)
 M=E.solve(limit)
 if M:
  path=Path(f'sslot{mode}-{len(H)}.json')
  path.write_text(json.dumps((sorted(H),[([*w],i,sorted(q))for (w,i),q in zip(P,E.choices)],[[sorted(c)for c in h]for h in G+M])))
  print('success',path,len(H),len(M),flush=True)
if __name__=="__main__":
 for m in sys.argv[2:]:checkall(sys.argv[1],int(m))

