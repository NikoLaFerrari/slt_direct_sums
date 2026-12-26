from cubeLP import *
from gen_sign import exact
def restricted(mode='',TD=6):
 lp=LP();x,le,eq=lp.x,lp.le,lp.eq
 ks=range(7)
 def N(k):return x('N',k) if 0<=k<=6 else E()
 def C(k):return x('C',k) if 3<=k<=5 else E()
 def X(k):return N(k)-C(k)
 def U(k):return (6-k)*N(k)-C(k)
 def L(k):return x('L',k) if 1<=k<=6 else E()
 def I(k):return x('I',k) if 1<=k<=6 else E()
 def g(a,d):return x('g',a,d) if 0<=a and 0<=d and a+d<=3 else E()
 def h(k,d):return x('h',k,d) if 0<=d<=min(3,k) else E()
 def M(k):return x('M',k)
 AD=[(a,d) for a in range(4) for d in range(4-a)]
 for k in ks:
  le(C(k),N(k),'C<=N',k)
  eq(k*N(k)+L(k),2*I(k)+U(k-1),'flips',k)
  if 'l' in mode:le(L(k),I(k),'lines',k)
  eq(N(k),sum(h(k,d) for d in range(4)),'local',k)
  le(I(k),sum(d*h(k,d) for d in range(4)),'local sign',k)
  for d in range(1,min(3,k)+1):le(d*h(k,d),(k-d+1)*h(k,d-1),'h down',k,d)
  if k in range(3,6):
   for cut in range(1,5):
    le(C(k),sum(comb(k,d) for d in range(cut))*M(k)+sum(h(k,d) for d in range(cut,4)),'touched',k,cut)
 for a,d in AD:
  if a:le(a*g(a,d),(7-a-d)*g(a-1,d),'gdown1',a,d)
  if d:le(d*g(a,d),(7-a-d)*g(a,d-1),'gdown2',a,d)
 eq(g(0,0),1,'g constant')
 eq(g(1,0),6,'g flags')
 eq(g(0,1),6,'g signs')
 eq(sum(N(k) for k in ks),sum(g(a,d) for a,d in AD),'global')
 le(sum(I(k)+U(k) for k in ks),sum((a+d)*g(a,d) for a,d in AD),'density')
 for i in range(1,4):le(sum(h(k,d) for d in range(i,4) for k in ks),sum(g(a,d) for a,d in AD if d>=i),'orientation',i)
 for k in [3] if 'a' not in mode else [1,3,5]:le(X(k),L(k+1)+(k+1)*X(k+1),'triangle',k)
 groups=[]
 for a in range(2):
  for b in range(2):
   upper=3-a-2*b
   for m in (range(upper+1) if 'e' in mode else [upper]):
    tag=a,b,m
    y=x('Y',*tag)
    def H(d,f):return x('H',*tag,d,f)
    Q=[(d,f) for d,f in AD if d<=m and f<=5-m]
    for d,f in Q:
     if d:le(d*H(d,f),(m-d+1)*H(d-1,f),'mdown',tag,d,f)
     if f:le(f*H(d,f),(6-m-f)*H(d,f-1),'fdown',tag,d,f)
    le(H(0,0),y,'markers',tag)
    if a or (m and 'e' in mode):eq(H(0,0),y,'marked',tag)
    T=sum(H(d,f) for d,f in Q)
    n4=x('C4',*tag);lt=x('LT',*tag)
    le(n4,m*T,'incoming',tag)
    if 'c' in mode:le(n4,15*m*y,'cap4',tag)
    fr=sum(f*H(d,f) for d,f in Q)
    mr=sum(d*H(d,f) for d,f in Q)
    if 'i' in mode:
     fi=x('IF',*tag);mi=x('IM',*tag)
     le(fi,fr,'free',tag);le(mi,mr,'selected',tag)
     le(n4+2*mi,m*T+lt,'targets',tag)
     if 'l' in mode:
      le(2*fi,(5-m)*T,'freehalf',tag);le(2*mi,m*T,'markhalf',tag)
    else:fi,mi=fr,E()
    groups.append({'a':a,'b':b,'m':m,'y':y,'T':T,'n4':n4,'lt':lt,'h':[sum(H(d,f) for d,f in Q if d+f==k) for k in range(4)],'fr':fi,'mr':mi})
 def ss(fn):return sum(fn(c) for c in groups)
 eq(ss(lambda z:z['y']),6,'count')
 eq(ss(lambda z:z['a']*z['y']),M(5),'mark5')
 le(M(4),ss(lambda z:z['m']*z['y']),'mark4')
 le(M(3),ss(lambda z:z['b']*z['y']),'mark3')
 for d in range(4):eq(h(5,d),ss(lambda z:z['h'][d]),'local 5',d)
 le(C(5),ss(lambda z:z['a']*z['T']),'charge5')
 eq(C(4),ss(lambda z:z['n4']),'charge4')
 if 'i' in mode:
  le(ss(lambda z:z['lt']),L(5),'L5')
  eq(I(5),ss(lambda z:z['fr']+z['mr']),'I5')
 else:le(C(4)+2*I(5),L(5)+ss(lambda z:z['m']*z['T']+2*z['fr']),'budget')
 return lp,locals()
def tryit(mode):
 lp,q=restricted(mode)
 y=lp.solve(dual=1)
 print(mode,len(lp.V),len(lp.rows),y.status,y.fun)
 if y.success:
  cert=exact(lp,y.x)
  agg=sum((lp.rows[i]*w for i,w in cert),E())
  assert agg[None]>0 and min(agg.values())>=0
  print('cert',len(cert),agg[None],Counter(lp.names[i][0] for i,w in cert))
if __name__=='__main__':
 for m in sys.argv[1:]:tryit(m)

