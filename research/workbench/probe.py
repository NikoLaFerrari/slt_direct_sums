from cubeLP import *
for t in range(8,3,-1):
 lp,q=model(t)
 def test(block,keep=None):
  ans=LP()
  ans.V=lp.V
  for s,r in zip(lp.names,lp.rows):
   if s[0] in block:continue
   if keep!=None and s[0] not in keep:continue
   ans.rows.append(r);ans.names.append(s)
  f=sum(q['N'](k) for k in q['KS'])
  res=ans.solve(f)
  return None if res.status==2 else (round(res.fun,3),[round(q['C'](k)(res.x),1) for k in q['KS']])
 print('t',t)
 for bs in (['complement'],['complement','crit bit','crit cap'],['crit bit'],['quot','quot g'],['sign alg'],['quot','quot g','complement','crit cap','crit bit','sign alg'],['crit','crit bit','crit cap','complement']):
  print(bs, test(bs))
 discard=[]
 for key in ('connected constant','bit edges','h cap','complement','crit bit','crit cap','crit','quot','quot g','cube','cube down','cube up','represented','h j','h d','g j','g d','bit alg','sign alg','N','up','moves','forced crit','lines','nocrit','alg','size'):
  if test(discard+[key])==None:discard.append(key)
 print('necessary',set(s[0] for s in lp.names)-set(discard))

