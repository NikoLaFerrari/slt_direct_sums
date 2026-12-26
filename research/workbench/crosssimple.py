from sparse_ex import *
def addcross(lp,q):
 t,b,KS,J=q['t'],q['b'],q['KS'],q['JS']
 x,le,eq=lp.x,lp.le,lp.eq
 sig=q['sig']; C=lambda k:q['C'](k,0)
 def h(k,d,j=0):return q['h'](k,0,d,0,0,j)
 def sf(k,f):return q['sf'](k,0,f)
 def M(r,l):return x('M',r,l)
 for k in KS:
  if 5-b<=k<=5:
   r=t-k; s=3-r;i=5-k
   for l in range(s+1):
    for d in range(r+1):
     le(comb(r,d)*M(r,l),h(r,d,l),0,'cube',r,d,l)
    if l:
     le((1+s-l)*M(r,l-1),l*M(r,l),0,'cube up',r,l)
   for w in sorted({a[i] for a,z,at in sig if a[i]}):
    e=sf(k,lambda a,z,at:max(0,a[i]-w))
    for l in range(1,min(4,k+1)+1):
     H=sum(h(k,d) for d in range(l,4))
     B=sum(comb(k,d) for d in range(l))
     le(C(k),e+w*(H+B*M(r,0)),0,'crit cap',k,w,l)
   if i:
    for w in sorted({v for a,z,at in sig for v in at[i] if v}):
     e=sf(k,lambda a,z,at:sum(max(0,v-w) for v in at[i]))
     for l in range(1,min(3,k+1)+1):
      H=sum(h(k,d,1) for d in range(l,3))
      B=sum(comb(k,d) for d in range(l))
      le(i*C(k),e+w*(H+B*i*M(r,s)),0,'crit bit',k,w,l)
 return lp
omit=['global flags D','global flags T','global IT','h cap','h cap f','g pure cap','T need','D low','T high','T low','lines T','lines D','h j','D crit']
def get(s):
 lp,q=split(*s)
 if s[0] in (5,6,7) and s[1]==s[3]==s[4]==0 and sum(s)==8:addcross(lp,q)
 return remove(lp,omit,1)
if __name__=='__main__':
 for s in cases+[(6,0,2,0,0),(5,0,3,0,0),(7,0,1,0,0)]:
  lp=get(s)
  wt=lp.solve(dual=1)
  print(s,lp.solve().status,len(lp.V),len(lp.rows),sum(y>0 for y in wt.x) if wt.success else '-')
  if wt.success and s[2] and s[0]+s[2]==8:print([n for n,y in zip(lp.names,wt.x) if y>0 and n[1] in ('crit cap','crit bit')])

