from cubeLP import *
from itertools import product,combinations
def elem(vals,d):
 return sum(prod(z) for z in combinations(vals,d))
from math import prod
def split(t,u,b,y=0,z=0,mode=0):
 p=y+z
 pv=[2]*y+[3]*z
 ps=2*y+3*z
 n=t+u+p
 assert n+b<=8 and b<=4
 lp=LP();x,le,eq=lp.x,lp.le,lp.eq
 sig=signatures(b)
 KS=range(t+1);LS=range(u+1);JS=range(min(3,b)+1);DS=range(4)
 pairs=list(product(KS,LS))
 W=[2]*(t+u)+pv
 def g(j,d):return x('g',j,d) if 0<=d<=min(3-j,n) and j in JS else E()
 def h(k,l,d,e,f,j):return x('h',k,l,d,e,f,j) if 0<=d<=k and 0<=e<=l and 0<=f<=p and d+e+f<=3-j and j in JS else E()
 def C(k,l):return x('C',k,l) if k+l+p<=5<=k+u+b+p else E()
 def UD(k,l):return x('UD',k,l) if 0<=k<t else E()
 def UT(k,l):return x('UT',k,l) if 0<=l<u else E()
 def LD(k,l):return x('LD',k,l) if k else E()
 def LT(k,l):return x('LT',k,l) if l else E()
 def ID(k,l):return x('ID',k,l) if k else E()
 def IT(k,l):return x('IT',k,l) if l else E()
 def N(k,l):return x('N',k,l)
 def sf(k,l,func):return sum((func(a,z,at)*x('V',k,l,m) for (a,z,at),m in sig.items()),E())
 def na(k,l,i):return sf(k,l,lambda a,z,at:a[i])
 def ca(k,l,i):return x('c',k,l,i) if k+l+p+i<=5<=k+u+i+p else E()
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
  le(UD(k,l),(t-k)*(N(k,l)-C(k,l)),'nocrit',k,l)
  eq(C(k,l),sum(ca(k,l,i) for i in range(b+1)),'crit',k,l)
  for i in range(b+1):
   if t+u+p+i==5:eq(na(k,l,i),ca(k,l,i),'allcrit',k,l,i)
   elif t+u+p+i<5:le(na(k,l,i),0,'too few',k,l,i)
   else:le(ca(k,l,i),na(k,l,i),'count',k,l,i)
  UTc=sum((5-k-l-p-i)*ca(k,l,i) for i in range(b+1))
  le(UTc,UT(k,l),'T low',k,l)
  le(UT(k,l),UTc+(u-l)*(N(k,l)-C(k,l)),'T high',k,l)
  le(sum(max(0,6-k-l-p-i)*na(k,l,i) for i in range(b+1)),UD(k,l)+UT(k,l)+C(k,l),'moves',k,l)
  le(sum(max(0,6-k-u-p-i)*(na(k,l,i)-ca(k,l,i)) for i in range(b+1)),UD(k,l),'D low',k,l)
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
def run(s):
 lp,q=split(*s)
 f=sum(q['N'](k,l) for k,l in q['pairs'])
 r=lp.solve(-f)
 if r.status==2:return -1
 return round(-r.fun,3)
if __name__=='__main__':
 shapes0=shapes()
 vals={}
 for s in sorted({s for pair in shapes0 for s in pair},reverse=True):
  if not sys.argv[1:] or s[0]>=int(sys.argv[1]):
   vals[s]=run(s)
   print(*s,vals[s],flush=True)
 print('excluded',sum(min(vals.get(s,0) for s in pair)<0 for pair in shapes0))

