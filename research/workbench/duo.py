from cubeLP import *
from itertools import product,combinations
def elem(vals,d):
 return sum(prod(z) for z in combinations(vals,d))
from math import prod
def split(t,u,b,y=0,z=0,mode=0,lp=None,side=0):
 p=y+z
 pv=[2]*y+[3]*z
 ps=2*y+3*z
 n=t+u+p
 assert n+b<=8 and b<=4
 if lp is None:lp=LP()
 def x(*a):return lp.x(side,*a)
 def le(a,b,*s):lp.le(a,b,side,*s)
 def eq(a,b,*s):lp.eq(a,b,side,*s)
 mmax=2 if t+u+b+p==6 else 0

 sig=signatures(b)
 KS=range(t+1);LS=range(u+1);JS=range(min(3,b)+1);DS=range(4)
 pairs=list(product(KS,LS))
 W=[2]*(t+u)+pv
 def g(j,d):return x('g',j,d) if 0<=d<=min(3-j,n) and j in JS else E()
 def h(k,l,d,e,f,j):return x('h',k,l,d,e,f,j) if 0<=d<=k and 0<=e<=l and 0<=f<=p and d+e+f<=3-j and j in JS else E()
 def C(k,l):return x('C',k,l) if k+l+p<=5<=k+u+b+p+mmax else E()
 def UD(k,l):return x('UD',k,l) if 0<=k<t else E()
 def UT(k,l):return x('UT',k,l) if 0<=l<u else E()
 def LD(k,l):return x('LD',k,l) if k else E()
 def LT(k,l):return x('LT',k,l) if l else E()
 def ID(k,l):return x('ID',k,l) if k else E()
 def IT(k,l):return x('IT',k,l) if l else E()
 def N(k,l):return x('N',k,l)
 def sf(k,l,func):return sum((func(a,z,at)*x('V',k,l,m) for (a,z,at),m in sig.items()),E())
 def na(k,l,i):return sf(k,l,lambda a,z,at:a[i])
 def alphas(k,l,i):return [a for a in range(min(mmax,t-k)+1) if k+l+p+i+a<=5<=k+u+i+p+a]
 def cw(k,l,i,a):return x('c',k,l,i,a) if a in alphas(k,l,i) else E()
 def ca(k,l,i):return sum((cw(k,l,i,a) for a in alphas(k,l,i)),E())
 def dc(k,l):return sum((a*cw(k,l,i,a) for i in range(b+1) for a in alphas(k,l,i)),E())
 terms={(k,l,j):[(d,e,f,h(k,l,d,e,f,j)) for d,e,f in product(range(k+1),range(l+1),range(p+1)) if d+e+f<=3-j] for j in JS for k,l in pairs}
 def hh(k,l,func):return sum((func(d,e,f,j)*v for j in JS for d,e,f,v in terms[k,l,j]),E())
 gs={}
 # a,b in each group count flags and signs
 for j in JS:
  for A,B,H,D,F in product(DS,repeat=5):
   if A+B>t or H+D>u or F>p or j+A+B+H+D+F>3:continue
   index=(j,A,B,H,D,F)
   gs[index]=v=x('g',*index)
   caps=[b-j,t-A-B,t-A-B,u-H-D,u-H-D,ps-sum(pv[:F])]
   for i,num in enumerate(index):
    if num:
     rr=list(index);rr[i]-=1
     le(num*v,(caps[i]+(pv[F-1] if i==5 else 1))*gs[tuple(rr)],'g down',index,i)
     if i==5:
      rr[i]=0;le(v,elem(pv,F)*gs[tuple(rr)],'g pure cap',index)
 def gsums(fun):return sum((fun(*r)*v for r,v in gs.items()),E())
 eq(gs[0,0,0,0,0,0],1,'constant')
 for j in JS:
  eq(sum(v for k,l in pairs for d,e,f,v in terms[k,l,j]),gsums(lambda i,*r:int(j==i)),'size',j)
  for a in range(1,4-j):
   H=sum(v for k,l in pairs for d,e,f,v in terms[k,l,j] if d+e+f>=a)
   le(H,gsums(lambda i,A,B,H,D,F:int(i==j and B+D+F>=a)),'quot g',j,a)
 le(sum(ID(k,l) for k,l in pairs),gsums(lambda i,A,B,H,D,F:B),'global ID')
 le(sum(IT(k,l) for k,l in pairs),gsums(lambda i,A,B,H,D,F:D),'global IT')
 le(sum(ID(k,l)+UD(k,l) for k,l in pairs),gsums(lambda i,A,B,H,D,F:A+B),'global ED')
 le(sum(IT(k,l)+UT(k,l) for k,l in pairs),gsums(lambda i,A,B,H,D,F:H+D),'global ET')
 le(sum(p*N(k,l) for k,l in pairs),2*gsums(lambda i,A,B,H,D,F:F),'global pure')

 le(sum(UD(k,l)+LD(k,l) for k,l in pairs),2*gsums(lambda i,A,B,H,D,F:A),'global flags D')
 le(sum(UT(k,l)+LT(k,l) for k,l in pairs),2*gsums(lambda i,A,B,H,D,F:H),'global flags T')
 for k,l in pairs:
  for j in JS:
   eq(sum(v for d,e,f,v in terms[k,l,j]),sf(k,l,lambda a,z,at:z[j]),'slices',k,l,j)
   le(h(k,l,0,0,0,j),comb(t,k)*comb(u,l)*comb(b,j),'h cap',k,l,j)
   for d,e,f,v in terms[k,l,j]:
    if d:le(d*v,(k+1-d)*h(k,l,d-1,e,f,j),'h d',k,l,j,d,e,f)
    if e:le(e*v,(l+1-e)*h(k,l,d,e-1,f,j),'h e',k,l,j,d,e,f)
    if f:
     le(f*v,(ps-sum(pv[:f-1]))*h(k,l,d,e,f-1,j),'h f',k,l,j,d,e,f)
     le(v,elem(pv,f)*h(k,l,d,e,0,j),'h cap f',k,l,j,d,e,f)
    if j:le(j*v,(b+1-j)*h(k,l,d,e,f,j-1),'h j',k,l,j,d,e,f)
  eq(N(k,l),sf(k,l,lambda a,z,at:sum(a)),'N',k,l)
  le(ID(k,l),hh(k,l,lambda d,e,f,j:d),'sign D',k,l)
  le(IT(k,l),hh(k,l,lambda d,e,f,j:e),'sign T',k,l)
  le(p*N(k,l),2*hh(k,l,lambda d,e,f,j:f),'pure',k,l)
  eq(UD(k-1,l),k*N(k,l)-2*ID(k,l)+LD(k,l),'up D',k,l)
  eq(UT(k,l-1),l*N(k,l)-2*IT(k,l)+LT(k,l),'up T',k,l)
  le(LD(k,l),ID(k,l),'lines D',k,l)
  le(LT(k,l),IT(k,l),'lines T',k,l)
  le(UD(k,l),(t-k)*(N(k,l)-C(k,l))+dc(k,l),'nocrit',k,l)
  le(dc(k,l),UD(k,l),'D crit',k,l)
  eq(C(k,l),sum(ca(k,l,i) for i in range(b+1)),'crit',k,l)
  for i in range(b+1):
   if t+u+p+i==5:eq(na(k,l,i),ca(k,l,i),'allcrit',k,l,i)
   elif t+u+p+i<5:le(na(k,l,i),0,'too few',k,l,i)
   else:le(ca(k,l,i),na(k,l,i),'count',k,l,i)
  UTc=sum((5-k-l-p-i)*ca(k,l,i) for i in range(b+1))-dc(k,l)
  le(UTc,UT(k,l),'T low',k,l)
  le(UT(k,l),UTc+(u-l)*(N(k,l)-C(k,l)),'T high',k,l)
  le(sum(max(0,6-k-l-p-i)*na(k,l,i) for i in range(b+1)),UD(k,l)+UT(k,l)+C(k,l),'moves',k,l)
  le(sum(max(0,6-k-u-p-i)*(na(k,l,i)-ca(k,l,i)) for i in range(b+1)),UD(k,l)-dc(k,l),'D low',k,l)
  le(sum(max(0,6-t-l-p-i)*(na(k,l,i)-ca(k,l,i)) for i in range(b+1)),UT(k,l)-UTc,'T need',k,l)
 return lp,locals()
def shapes():
 import json
 sys.path.insert(0,'project/search')
 import normalize_profiles as p
 rows=json.load(open('project/search/reduced925.json'));ids=[[p.TABLES.index((tuple(a),tuple(b))) for a,b in l] for l in rows]
 def s(a,side):
  shape=p.shape(a,side)
  return (a.count(9),shape.count('T')-a.count(9),shape.count('B'),shape.count('P'),shape.count('Q'))
 return [(s(a,0),s(a,1)) for a in ids]
def addtouch(lp,q,rq):
 x,le,eq=q['x'],q['le'],q['eq']
 t,u,b,p,pv=q['t'],q['u'],q['b'],q['p'],q['pv']
 K,L,J=q['KS'],q['LS'],q['JS']
 hf=q['h'];C,N=q['C'],q['N']
 def M(k):return x('M',k)
 def H(k):return x('H',k)
 def Z(k,l,d,e,f,j):return x('Z',k,l,d,e,f,j)
 def V(k,l,m):return x('VM',k,l,m)
 def sf(k,l,func):return sum((func(a,z,at)*V(k,l,m) for (a,z,at),m in q['sig'].items()),E())
 def RV(k,l,j):return q['terms'][k,l,j]
 def zh(k,l,func):return sum((func(d,e,f,j)*Z(k,l,d,e,f,j) for j in J for d,e,f,v in RV(k,l,j)),E())
 def IW(k,l):return x('IW',k,l) if l else E()
 def LW(k,l):return x('LW',k,l) if l else E()
 def UW(k,l):return x('UW',k,l) if 0<=l<u else E()
 def TD(k,l):return x('IDM',k,l) if k else E()
 def NM(k,l):return zh(k,l,lambda *a:1)
 def face(k,a,l0,m,n):
  # Forced opposite face from a source critical at k with a active D stars
  return x('face',k,a,l0,m,n)
 uns=rq['u'];bs=rq['b'];ps=rq['p']
 for k in K:
  eq(H(k),rq['x']('H',t-k),'mirror',k)
  le(H(k),sum(hf(k,l,0,0,0,0) for l in L),'H low',k)
  for l in L:le(hf(k,l,0,0,0,0),comb(u,l)*H(k),'H cap',k,l)
  le(M(k),H(k),'sub',k)
  le(H(k),comb(t,k),'H',k)
  for a in range(q['mmax']+1):
   car=sum(q['cw'](k,l,i,a) for l in L for i in range(b+1))
   rv=3-(t-k)+a-ps
   cases=[(l0,m,rv-m) for m in range(uns+1) if 0<=rv-m<=bs for l0 in range(uns-m+1)]
   le(sum(face(k,a,*args) for args in cases),car,'faces',k,a)
   if not cases:le(car,0,'no faces',k,a)
   if a==0:allface=[]
   allface.extend((a,)+args for args in cases)
  eq(M(k),sum(face(k,*args) for args in allface),'M',k)
  if not allface:continue
  r=t-k
  for l in range(uns+1):
   def forced(j=0,allrows=False):
    return sum(comb(m,l-l0)*((2**(ps+r+n) if allrows else comb(n,j)))*face(k,a,l0,m,n) for a,l0,m,n in allface if l0<=l<=l0+m and (allrows or a==0))
   le(forced(allrows=True),rq['N'](r,l),'mass',k,l)
   for j in rq['JS']:
    for d in range(r+1):
     for f in range(ps+1):
      if j+d+f<=3:le(comb(r,d)*comb(ps,f)*forced(j),rq['h'](r,l,d,0,f,j),'forced',k,l,d,f,j)
  for l in L:
   for m in q['sig'].values():le(V(k,l,m),x('V',k,l,m),'touched slice',k,l,m)
   for i in range(b+1):
    le(q['ca'](k,l,i),sf(k,l,lambda a,z,at:a[i]),'touch crit',k,l,i)
   for j in J:
    eq(sum(Z(k,l,d,e,f,j) for d,e,f,v in RV(k,l,j)),sf(k,l,lambda a,z,at:z[j]),'touch size',k,l,j)
    le(Z(k,l,0,0,0,j),comb(u,l)*comb(b,j)*M(k),'touch cap',k,l,j)
    le(hf(k,l,0,0,0,j)-Z(k,l,0,0,0,j),comb(u,l)*comb(b,j)*(H(k)-M(k)),'untouch cap',k,l,j)
    for d,e,f,v in RV(k,l,j):
     z=Z(k,l,d,e,f,j)
     le(z,v,'touch restriction',k,l,d,e,f,j)
     for idx,nc in enumerate((d,e,f,j)):
      if not nc:continue
      rr=[d,e,f,j];rr[idx]-=1
      cap=[k+1-d,l+1-e,sum(pv[f-1:]),b+1-j][idx]
      le(nc*z,cap*Z(k,l,*rr),'touch down',idx,k,l,d,e,f,j)
      le(nc*(v-z),cap*(hf(k,l,*rr)-Z(k,l,*rr)),'untouch down',idx,k,l,d,e,f,j)
   for idx,val,val0,coeff in [(0,TD(k,l),q['ID'](k,l),2),(1,IW(k,l),q['IT'](k,l),2),(2,p*NM(k,l),p*N(k,l),1)]:
    vv=zh(k,l,lambda *a:a[idx]); vv0=q['hh'](k,l,lambda *a:a[idx])
    le(coeff*val,2*vv,'touch sign',idx,k,l)
    le(coeff*(val0-val),2*(vv0-vv),'untouch sign',idx,k,l)
    le(val,val0,'touch I',idx,k,l)
   eq(UW(k,l-1),l*NM(k,l)-2*IW(k,l)+LW(k,l),'touch up',k,l)
   le(LW(k,l),q['LT'](k,l),'touch L',k,l)
   le(UW(k,l),q['UT'](k,l),'touch UT',k,l)
   le(UW(k,l),(u-l)*NM(k,l),'touch UT cap',k,l)
   le(q['UT'](k,l)-UW(k,l),(u-l)*(N(k,l)-NM(k,l)),'untouch UT cap',k,l)
   utc=sum((5-k-l-p-i)*q['ca'](k,l,i) for i in range(b+1))-q['dc'](k,l)
   le(utc,UW(k,l),'touch T low',k,l)
   le(UW(k,l),utc+(u-l)*(NM(k,l)-C(k,l)),'touch T high',k,l)
   le(sf(k,l,lambda a,z,at:sum(max(0,6-t-l-p-i)*a[i] for i in range(b+1)))-sum(max(0,6-t-l-p-i)*q['ca'](k,l,i) for i in range(b+1)),UW(k,l)-utc,'touch T need',k,l)
  le(M(k),sum(Z(k,l,0,0,0,0) for l in L),'M low',k)
 # critical faces where two pure coordinates vary consume cycle dimensions
 if ps==2:
  w=E()
  for k in K:
   for a in range(q['mmax']+1):
    rv=3-(t-k)+a-ps
    for m in range(uns+1):
     if 0<=rv-m<=bs:
      for l0 in range(uns-m+1):
       w+=(2 if a==0 else 3*2**a)*face(k,a,l0,m,rv-m)
  le(w,prod(rq['pv'])*(1+2*(t+uns)+bs),'pure cycles')
 return locals()

def duo(s,r):
 lp,q=split(*s)
 _,rq=split(*r,lp=lp,side=1)
 if s[0]:
  a=addtouch(lp,q,rq)
  b=addtouch(lp,rq,q)
 return lp,q,rq
def one(s):
 lp,q=split(*s)
 f=sum(q['N'](k,l) for k,l in q['pairs'])
 r=lp.solve(-f)
 if r.status==2:return -1
 return round(-r.fun,3)
def test2(s,r):
 lp,q,rq=duo(s,r)
 f=sum(q['N'](k,l) for k,l in q['pairs'])
 v=lp.solve(-f)
 if v.status==2:return -1
 return round(-v.fun,3)
def cacheone(file='ones.log'):
 return {tuple(map(int,l.split()[:5])):float(l.split()[5]) for l in open(file) if 'excluded' not in l}
def ex(s,vals):
 t,u,b,p,q=s
 return any(vals.get((r,u+t-r+h,b,p-h,q),0)<0 for h in range(p+1) for r in range(t+1))
def pairs0(vals,n):
 return Counter(tuple(sorted(pair)) for pair in shapes() if pair[0][0]>=n and not any(ex(s,vals) for s in pair))
if __name__=='__main__':
 shapes0=shapes()
 vals={}
 if len(sys.argv)==1:
  for s in sorted({s for pair in shapes0 for s in pair},reverse=True):
   vals[s]=one(s)
   print(*s,vals[s],flush=True)
  print('excluded',sum(any(ex(s,vals) for s in pair) for pair in shapes0))
 else:
  vals=cacheone()
  par=pairs0(vals,int(sys.argv[1]))
  counts=Counter()
  for pair,n in sorted(par.items(),reverse=True):
   s,r=pair
   v=test2(s,r)
   if v<0:counts[s[0]]+=n
   print(*s,*r,n,v,flush=True)
  print('excluded',counts)

