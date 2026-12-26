from duo import *
from cubeLP import model
from collections import Counter
cases=[tuple(map(int,s)) for s in '30410 31210 40201 40310 40400 41110 41200 51010 60001 60100 60110 70000 70010'.split()]
cases+= [(8,0,0,0,0)]
def remove(lp,names,keys=False):
 new=LP();new.V=lp.V
 for row,na in zip(lp.rows,lp.names):
  if na[keys] in names:continue
  new.names.append(na);new.rows.append(row)
 return new
def test(lp,keys=1):
 names=[a[keys] for a in lp.names]
 ds=[]
 for key in ['global flags D','global flags T','global ID','global IT','h cap','h cap f','g pure cap','T need','D low','T high','T low','lines T','lines D','nocrit','global pure','pure','crit bit','crit cap','represented','quot g','complement','h j','g j','quot','forced crit','lines','cube up','cube down','bit alg','A']:
  if key not in names:continue
  if remove(lp,ds+[key],keys).solve().status==2:ds.append(key)
 print(set(names)-set(ds),flush=True)
if __name__=='__main__':
 for s in cases:
  lp,q=split(*s)
  print(s,lp.solve().status,end=' ')
  test(lp)
 for t in (6,5):
  print(t,end=' ')
  test(model(t)[0],0)
