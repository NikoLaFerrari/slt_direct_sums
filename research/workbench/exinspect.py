from excepair import *
def inspect(s,mode='fw',key='min',cfg=(),func=both):
 lp,q,v=func(*s,mode,*cfg)
 def tt(y,f):return sum(y[f](k) for k in y['K'])
 cost=E()
 if key!='-':
  cost=sum(tt(o,'C' if key=='crit' else 'N') for o in (q,v))
  if key=='max':cost=-cost
 z=lp.solve(cost)
 print(s,cfg,z.status)
 if z.status:return
 r=lambda a:f'{float(a(z.x)):6.1f}'
 for o in (q,v):
  N,C,I,U,W,L,wu,H=[o[j] for j in ('N','C','I','U','W','L3','wu','H')]
  print('      H     N     C1    C0    I     U      W     L     M')
  for k in o['K']:
   print(k,' '.join(r(w) for w in [H(k,0,0,0,0),N(k),wu(k,1),wu(k,0),I(k),U(k),W(k),L(k)]), ' '.join(r(o['x']('M',k,i,a,w,0)) if (o['side'],'M',k,i,a,w,0) in lp.v else ' ' for i in range(o['b']+1) for a,w in o['opts'](k,i)))
  print('N',r(tt(o,'N')),'C',r(tt(o,'C')),'G',[r(o['gs'](lambda *ix:int(sum(ix)==j))) for j in range(4)])
if __name__=='__main__':
 for key in sys.argv[1:]:inspect(tuple(map(int,key)),cfg=(4,4,2,2,5,5))

