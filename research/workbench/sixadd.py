from lp6_strength import *
from math import comb
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options detected.*')
import lp6
lin=lp6.linprog
def newlin(*args,**kwargs):
 kwargs['options']['threads']=1
 return lin(*args,**kwargs)
lp6.linprog=newlin

def addsign(M,N,total,bs,y,x,db):
 for p in (0,1,2):
  n=6-p
  b=bs[p]
  gs={(a,d):M.var(('g',p,a,d)) for a in range(4) for d in range(4-a)}
  for (a,d),g in gs.items():
   if a:M.cons([(g,a),(gs[a-1,d],a+d-n-1)])
   if d:M.cons([(g,d),(gs[a,d-1],a+d-n-1)])
  for i in range(4):M.eq([(b[i],-1)]+[(gt,1) for (a,d),gt in gs.items() if a+d==i])
  h={(k,d):M.var(('h',p,k,d)) for k in range(n+1) for d in range(min(k,3)+1)}
  def flip(k):
   return [(v,n) for v,u in x[1,p,k-1] if u in (3,7)] if k else []
  def up(k):
   return [(v,n) for v,u in x[1,p,k] if u in (5,6,7)] if k<n else []
  def flagedge(k):
   return [(v,n*(1+(u==7))) for v,u in x[1,p,k] if u in (5,6,7)] if k<n else []
  for k in range(n+1):
   M.eq(N[p,k]+[(v,-1) for (r,d),v in h.items() if k==r])
   M.cons(flip(k)+[(v,-d) for (r,d),v in h.items() if k==r])
   M.cons([(h[k,0],1)],comb(n,k))
   for d in range(1,min(k,3)+1):M.cons([(h[k,d],d),(h[k,d-1],d-k-1)])
  for i in range(1,4):M.cons([(v,1) for (r,d),v in h.items() if d>=i]+[(g,-1) for (a,d),g in gs.items() if d>=i])
  M.cons([z for k in range(n+1) for z in flip(k)]+[(g,-d) for (a,d),g in gs.items()])
  M.cons([z for k in range(n+1) for z in flagedge(k)]+[(g,-2*a) for (a,d),g in gs.items()])

def runswitch(M,N,total,bs,y,x,db,mode):
 if 's' in mode:addsign(M,N,total,bs,y,x,db)
 if 'f' in mode:fixed(M,N,total,bs,y,x,db)
 if 'm' in mode:markedlines(M,N,total,bs,y,x,db)
 if 'p' in mode:projhard(M,N,total,bs,y,x,db)
 if 'b' in mode:graphcost(M,N,total,bs,y,x,db)
 if 'l' in mode:lowerflip(M,N,total,bs,y,x,db)
 if 'r' in mode:slots(M,N,total,bs,y,x,db)
 if '5' in mode:local5(M,N,total,bs,y,x,db)
def go(mode,lo=45,hi=60,target='feas',depth=3):
 M,N,total,bs,y,x,db=lp(depth=depth)
 strengthen(M,N,total,bs,y,x,db,1,lo,hi)
 runswitch(M,N,total,bs,y,x,db,mode)
 obj={'feas':[],'min':total(0),'max':weighted(total(0),-1),'min-b':[(bs[0][2],1)],'max-b':[(bs[0][2],-1)]}[target]
 start=clock()
 res=M.solve(obj)
 if res.success:
  for p in range(7):
   print('p',p,'N',sum(k*res.x[v] for v,k in total(p)).round(2),'b',res.x[bs.get(p,[])].round(2),'n by weight',[round(sum(float(res.x[v]) for v,k in N[p,r]),2) for r in range(7-p)],'defects',[round(sum(float(res.x[v])*k for v,k in y[p,r]),2) for r in range(6-p)])
 print('time',clock()-start,flush=True)
def main():
 go(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5]) if len(sys.argv)>5 else 3)

def projhard(M,N,total,bs,y,x,db):
 import os
 mode=os.environ.get('SLT_MODE','qq')
 cut=int(os.environ.get('SLT_CUT','6'))
 D=9 if mode=='qq' else 6
 m=2 if mode=='qq' else 1
 for k in range(cut-m-1):M.cons(y[0,k],0)
 if cut==6:
  row=[]
  for a in range(m+1):
   k=5-a
   H=M.var(('critical H',k))
   row.append((H,[1,3,6][a]))
   for c in range(1,5):
    M.cons(y[0,k]+[(H,-sum(comb(k,d) for d in range(c)))]+[(M.var(('h',0,k,d)),-1) for d in range(c,4)])
  M.cons(row,6*D)
def graphcost(M,N,total,bs,y,x,db,D=9):
 m=[M.var(('critical H',k),hi=comb(6,k)) for k in range(6)]
 H=[M.var(('h',0,k,0)) for k in range(7)]
 for k in range(3):M.eq([(m[k],1)],0)
 for k in range(6):M.cons([(m[k],1),(H[k],-1)])
 for k in range(7):M.cons([(H[k],1)],comb(6,k))
 # Each support counted once, and instead 2,6,12 for supports forcing an opposite face
 M.cons([(v,1) for v in H]+[(m[5],1),(m[4],5),(m[3],11)],13*D)
 # A support with any critical row has a whole opposite sign cube.
 # Let g count the actual number of G contexts, and d their cycle dimensions.
 g=[M.var(('contexts',k)) for k in range(7)]
 for k in range(7):
  M.cons([(g[k],1),(H[k],-(1<<(6-k)))])
  M.cons([(H[k],1),(g[k],-1)]+([(m[k],(1<<(6-k))-1)] if k<6 else []))
 M.cons([(v,1) for v in g]+[(m[4],2),(m[3],4)],13*D)
 # Each residual row has >=3 moves (no D star active if critical).
 # A partner with r=0,1,2 hence has at least 4-r upward moves.
 for k in (4,5,6):
  M.cons([(g[k],k-2),(g[k-1],k-7)])
 # counting from fully saturated supports into neighbors
 for k in (4,5):
  M.cons([(m[k],(k-2)*2**(6-k)),(g[k-1],k-7)])
def lowerflip(M,N,total,bs,y,x,db):
 for p in (0,1,2):
  n=6-p
  for k in range(1,n+1):
   I=[(v,n) for v,u in x[1,p,k-1] if u in (3,7)]
   M.cons(weighted(N[p,k],k)+weighted(I,-1)+[(M.var(('h',p,k,0)), -k*(1<<(k-1)))])
   if not p and 3<=k<=5:
    M.cons(weighted(y[p,k],k)+weighted(I,-1)+[(M.var(('critical H',k)), -k*(1<<(k-1)))])
def slots(M,N,total,bs,y,x,db):
 m=[M.var(('critical H',k)) for k in range(6)]
 M.cons([(m[5],1),(m[4],1),(m[3],2)],18)
 # A size-four critical support marked j must project from a size-five set missing j.
 # A size-five support has at most three such marks, since each costs at least 3.
 M.cons(y[0,4]+weighted(N[0,5],-3))
 M.cons(y[0,3]+weighted(N[0,4],-2))
 M.cons(y[0,4]+y[0,5]+weighted(N[0,5],-3))
 M.cons(y[0,3]+weighted(N[0,4],-1))
 M.cons(y[0,4]+[(m[3],30)]+weighted(y[0,5],3)+weighted(N[0,5],-3),180)
 M.cons(y[0,4]+weighted(y[0,5],-2)+weighted(N[0,5],-3)+weighted(y[0,5],3))
 # Same when the fifth support is noncritical all its rows count in X5, candidates are uniform at each j.
 M.cons(y[0,4]+[(m[3],30)]+y[0,5]+weighted(N[0,5],-1),180)
 M.cons(y[0,4]+[(m[5],-30)]+weighted(y[0,5],3)+weighted(N[0,5],-3))
 L5=[(v,6) for v,u in x[1,0,4] if u==7]
 M.cons(y[0,4]+[(m[5],-64)]+weighted(y[0,5],5)+weighted(N[0,5],-3)+weighted(L5,-1))
 # incidence between S4 rows and S5 rows which have no target
 M.cons(weighted(y[0,5],3)+[(m[5],-24)]+weighted(N[0,4],-14)+weighted(y[0,4],14))
 # Contributions involving at least one mark at k5 are bounded by S5 occupancy and two active coordinates.
 M.cons(weighted(y[0,4],3)+weighted(N[0,5],-9)+weighted(y[0,5],9)+[(m[3],48)]+weighted(N[0,4],-28)+weighted(y[0,4],28),288)
 M.cons(weighted(y[0,5],3)+[(m[3],24)]+weighted(N[0,4],-14)+weighted(y[0,4],14),144)
 # e4 upper bound via full sign families whose shadows are all covered
 M.cons(weighted(y[0,4],4)+weighted(y[0,5],6)+weighted(N[0,5],-6)+[(m[3],120)]+weighted(N[0,4],-4)+weighted(y[0,4],4),720) if False else None
def local5(M,N,total,bs,y,x,db):
 # group S5 supports according to slots for critical S4 children
 # a=1 if critical S5 present. b=1 if a critical S3 row omits this direction.
 grp=[]; sums=defaultdict(list)
 for a in range(2):
  for b in range(2):
   for j in range(3-a-2*b+1):
    m=M.var(('mark5',a,b,j))
    sums['count'].append((m,1))
    if a:sums['m5'].append((m,1))
    if b:sums['m3'].append((m,1))
    if j:sums['m4'].append((m,j))
    H={}
    nt=[];wfree=[];wtarget=[]
    for d in range(j+1):
     for e in range(min(5-j,3-d)+1):
      H[d,e]=v=M.var()
      nt.append((v,1))
      wtarget.append((v,d));wfree.append((v,e))
      sums['h'+str(d+e)].append((v,1))
      if d:M.cons([(v,d),(H[d-1,e],d-1-j)])
      if e:M.cons([(v,e),(H[d,e-1],e-6+j)])
    M.cons([(H[0,0],1),(m,-1)])
    if a or j:M.eq([(H[0,0],1),(m,-1)])
    cm=M.var(); c4=M.var(); LT=M.var()
    M.cons([(cm,1)]+weighted(nt,-a))
    if a:M.cons([(cm,-1),(m,1)])
    M.cons([(c4,1),(m,-15*j)])
    M.cons([(c4,-1),(m,j)])
    M.cons([(c4,1)]+weighted(nt,-j))
    M.cons([(c4,1)]+weighted(nt,j)+[(m,-32*j),(LT,-1)])
    # Noncritical S4 from non-targets must cover all sign deficits on the free bits
    sf=M.var();st=M.var()
    M.cons([(sf,1)]+weighted(wfree,-1));M.cons([(st,1)]+weighted(wtarget,-1))
    M.cons([(sf,2)]+weighted(nt,j-5));M.cons([(st,2)]+weighted(nt,-j))
    M.cons([(c4,1),(st,2),(LT,-1)]+weighted(nt,-j))
    sums['C5'].append((cm,1));sums['C4'].append((c4,1));sums['I'].extend([(sf,1),(st,1)])
    sums['L'].append((LT,1))
 M.eq(sums['count'],6)
 m3=M.var(('critical H',3));m4=M.var(('critical H',4));m5=M.var(('critical H',5))
 M.eq(sums['m5']+[(m5,-1)])
 M.cons([(m4,1)]+weighted(sums['m4'],-1))
 M.cons([(m3,1)]+weighted(sums['m3'],-1))
 for d in range(4):M.eq(sums['h'+str(d)]+[(M.var(('h',0,5,d)),-1)])
 M.eq(sums['C5']+weighted(y[0,5],-1))
 M.eq(sums['C4']+weighted(y[0,4],-1))
 M.eq(sums['I']+[(v,-6) for v,u in x[1,0,4] if u in (3,7)])
 M.cons(sums['L']+[(v,-6) for v,u in x[1,0,4] if u==7])
