from sixadd import *
def build(mode='5sp',pure=9):
 classes,db=get_data();M=Model()
 N=defaultdict(list);y=defaultdict(list);x=defaultdict(list)
 sig=defaultdict(list); total=[];z3=[];z2=[];b=[];eall=[];one=[]
 def keep(k):return (k.count(0)<=1 and (0 not in k or sum(a>=3 for a in k)>=3))
 for full in combinations_with_replacement(range(6),6):
  if not keep(full):continue
  v=M.var(('full',*full));total.append((v,1))
  w=sum(a>=3 for a in full)
  N[0,w].append((v,1))
  if full.count(0):y[0,w].append((v,1))
  for s,runs in [(1,Counter(combinations(full,1))),(3,Counter(combinations(full,3)))]:
   for mark,n in runs.items():
    r=w-sum(a>=3 for a in mark)
    sig[s,r,mark].append((v,n))
 for r in range(6):
  for mask in classes[1]:
   if not mask:continue
   v=M.var(('line',r,mask))
   x[1,0,r].append((v,mask))
   eall.append((v,6*(mask.bit_count()-1)))
   for mark,c in db[1,mask][1].items():sig[1,r,mark].append((v,-6*c))
 for r in range(4):
  for h in classes[3]:
   if not h:continue
   _,counts,hist,z,b0=db[3,h]
   if any(0 in k and r+sum(a>=3 for a in k)<3 for k in counts):continue
   v=M.var(('T',r,h))
   b.append((r,h,v))
   for mark,c in counts.items():sig[3,r,mark].append((v,-c))
   if z:z3.append((v,z))
   cost=sum(db[2,w][3] for pr in db[3,h][0] for w in pr[:3])
   if cost:z2.append((v,cost))
 for row in sig.values():M.eq(row)
 # z2 is counted four times. Triple template sizes, unweighted.
 g={(a,d):M.var(('g',a,d)) for a in range(4) for d in range(4-a)}
 for (a,d),v in g.items():
  if a:M.cons([(v,a),(g[a-1,d],a+d-7)])
  if d:M.cons([(v,d),(g[a,d-1],a+d-7)])
 M.eq([(g[0,0],1)],1)
 M.eq([(g[0,1],1)],6); M.eq([(g[1,0],1)],6)
 M.eq(total+[(v,-1) for v in g.values()])
 M.cons(eall+[(v,-a-d) for (a,d),v in g.items()])
 M.cons(z2+[(v,-4*comb(a+d,2)) for (a,d),v in g.items()])
 M.cons(z3+[(v,-int(a+d==3)) for (a,d),v in g.items()])
 h={(k,d):M.var(('h',0,k,d)) for k in range(7) for d in range(min(k,3)+1)}
 def flip(k):
  return [(v,6) for v,u in x[1,0,k-1] if u in (3,7)]
 for k in range(7):
  M.eq(N[0,k]+[(v,-1) for (r,d),v in h.items() if k==r])
  M.cons(flip(k)+[(v,-d) for (r,d),v in h.items() if k==r])
  M.cons([(h[k,0],1)],comb(6,k))
  for d in range(1,min(k,3)+1):M.cons([(h[k,d],d),(h[k,d-1],d-k-1)])
 for i in range(1,4):M.cons([(v,1) for (r,d),v in h.items() if d>=i]+[(t,-1) for (a,d),t in g.items() if d>=i])
 M.cons([z for k in range(7) for z in flip(k)]+[(v,-d) for (a,d),v in g.items()])
 if 'v' in mode:
  # Occupied triples and their degree-three contribution
  for r in range(4):
   M.cons([(v,1) for i,m,v in b if i==r],20*comb(3,r)*2**r)
  pvs=[]
  for m in classes[3]:
   down,runs,hist,z,b0=db[3,m]
   if not m or any(0 in t[:3] for t in down) or not valid(3,m,3):continue
   if any(db[2,row[-1]][4] for row in down):continue
   pvs.append((m,M.var(('P',m))))
  M.eq([(v,1) for m,v in pvs],20)
  for r in range(4):
   M.eq([(v,1) for i,m,v in b if i==r]+[(v,-db[3,m][2][r]) for m,v in pvs])
   M.cons([(v,sum(n for a,n in db[3,m][1].items() if 0 in a and sum(k>=3 for k in a)==r)) for m,v in pvs]+[(v,-1) for i,m,v in b if i==r and not db[3,m][4]])
  M.cons([(v,1) for (a,d),v in g.items() if a+d==3]+[(v,-db[3,m][3]) for m,v in pvs])
  M.cons([(v,4) for (a,d),v in g.items() if a+d==2]+[(v,-sum(db[2,row[-1]][3] for row in db[3,m][0])) for m,v in pvs])
 if 'u' in mode:
  for r in range(4):
   M.cons([(v,1) for i,m,v in b if i==r],20*comb(3,r)*2**r)
 if 'f' in mode:
  # Each slice class retained after fixing a label has rank at most three
  for fix in [0,1]:
   for i in range(4):
    pass
 arg=M,N,None,None,y,x,db
 if 'p' in mode:projhard(*arg)
 if 'r' in mode:slots(*arg)
 if '5' in mode:local5(*arg)
 if 'b' in mode:graphcost(*arg)
 if 'z' in mode:
    r=M.var(('r',0))
    M.cons([(r,1)]+[(v,-1) for (a,d),v in g.items() if a+d==2])
    M.cons(z2+[(r,-36)])
    M.cons(z2+[(r,4)]+weighted(eall,-4),-48)
    M.cons(weighted(z3,12)+[(r,4)]+weighted(z2,-1))
 return M,N,y,total
def go(mode):
 M,N,y,total=build(mode)
 v=M.solve([] if len(sys.argv)<3 else total)
 if v.success:
  print('N',sum(v.x[i] for i,k in total),'n by weight',[round(sum(float(v.x[i]) for i,k in N[0,r]),2) for r in range(7)],'defects',[round(sum(float(v.x[i])*k for i,k in y[0,r]),2) for r in range(6)])
if __name__=='__main__':go(sys.argv[1])

