from sixadd import *
def threes(depth=3,pro=0,mode='sp',pure=9):
 n=6
 classes,db=get_data();M=Model()
 x=defaultdict(list);N=defaultdict(list);Z=defaultdict(list);C=defaultdict(list)
 y=defaultdict(list);marked_eq=defaultdict(list)
 start=clock()
 for s in range(depth+1):
  for p,m,f,r in indices(n,s):
   if s+p>depth+pro:continue
   if s==3 and p>pro:continue
   for h in classes[s]:
    sub,runs,hist,z,b=db[s,h]
    if not f:
     if not h or any(0 in t[:3] for t in sub): continue
     if m<=2 and b:continue
    var=M.var((s,p,r,h))
    x[s,p,r].append((var,h))
    if s==0 and h:N[p,r].append((var,1))
    if z:Z[s,p].append((var,z))
    if s and not b and h:C[s,p,r].append((var,1))
    if s==1 and h==4:y[p,r].append((var,m))
    if s==depth:
     for sig,c in runs.items():marked_eq[p,r,sig].append((var,c*comb(m,depth)))
   M.eq([(v,1) for v,_ in x[s,p,r]],comb(f,r)*2**r)
 for s in range(1,depth+1):
    for p,m,f,r in indices(n,s):
      if s+p>depth+pro or (s==3 and p>pro):continue
      eq=defaultdict(list)
      for var,h in x[s,p,r]:
       c=Counter((k,u) for cell in db[s,h][0] for k,u in zip(('pr','pr','ce','del'),cell))
       for key,z in c.items():eq[key].append((var,z*(f+1)))
      for k,pr,rr,t in [('pr',p,r+1,r+1),('ce',p,r,f+1-r),('del',p+1,r,f+1)]:
       for v,u in x[s-1,pr,rr]:eq[k,u].append((v,-s*t))
      for row in eq.values():M.eq(row)
 for p in range(pro+1):
    m=n-p
    for full in combinations_with_replacement(range(6),m):
     if full.count(0)>1:continue
     v=M.var(('full',p,*full))
     w=sum(k>=3 for k in full)
     for sig,z in Counter(combinations(full,depth)).items():
      r=w-sum(k>=3 for k in sig)
      marked_eq[p,r,sig].append((v,-z))
 for row in marked_eq.values():M.eq(row)
 def total(p):
    return [v for i in range(n-p+1) for v in N[p,i]]
 bs={}
 for p in range(min(depth+pro+1,3)):
    m=n-p
    bs[p]=[M.var(('B',p,i)) for i in range(4)]
    b=bs[p]
    M.eq([(b[0],1)],1)
    M.eq([(b[1],1)],2*m)
    M.eq(total(p)+[(i,-1) for i in b])
    for s in (1,2,3):
     M.cons([(b[s],s),(b[s-1],-2*(m-s+1))])
     if s>depth or s+p>depth+pro:continue
     if s==3 and p>pro:continue
     M.cons(weighted(Z[s,p],comb(m,s))+[(b[j],-comb(j,s)) for j in range(s,4)])
    M.cons(weighted(total(p),-1),-2**(m-1))
 for p in range(1,depth+pro):
    for r in range(n-p):
        for s in range(1,min(p,depth)+1):
            M.cons(y[p,r]+weighted(C[s,p-s,r],-1))
 if 's' in mode:addsign(M,N,total,bs,y,x,db)
 if 'b' in mode:graphcost(M,N,total,bs,y,x,db)
 if 'l' in mode:lowerflip(M,N,total,bs,y,x,db)
 if 'r' in mode:slots(M,N,total,bs,y,x,db)
 if '5' in mode:local5(M,N,total,bs,y,x,db)
 if 'p' in mode:projhard(M,N,total,bs,y,x,db)
 if 'q' in mode:
    for s,p,r in list(x):
      if s>0 and p>=2:
       for v,h in x[s,p,r]:
        if not valid(s,h,p):M.eq([(v,1)],0)
 if 'z' in mode:
    for p in range(min(3,pro+1)):
     m=n-p
     nn=comb(m,2);r=M.var(('r',p))
     M.cons([(r,1),(bs[p][2],-1)])
     M.cons(weighted(Z[2,p],nn)+[(r,-(1+2*(m-2)))])
     M.cons(weighted(Z[2,p],nn)+[(r,1)]+weighted(Z[1,p],-m),-2*m)
     M.cons(weighted(Z[3,p],3*comb(m,3))+[(r,1)]+weighted(Z[2,p],-nn))
 if 'g' in mode:
    plist=[]
    for h in classes[3]:
     down,runs,hist,z,b=db[3,h]
     if not h or any(0 in t[:3] for t in down) or not valid(3,h,3):continue
     if any(db[2,row[-1]][4] for row in down):continue
     plist.append((M.var(('P',h)),h))
    print('projection shapes',len(plist))
    M.eq([(v,1) for v,_ in plist],1)
    for r in range(4):
     M.eq(N[3,r]+[(v,-db[3,h][2][r]) for v,h in plist])
     M.cons([(v,sum(n for a,n in db[3,h][1].items() if 0 in a and sum(k>=3 for k in a)==r)) for v,h in plist]+weighted(C[3,0,r],-1))
    for p,bb in bs.items():
     M.cons([(bb[3],1)]+[(v,-comb(6-p,3)*db[3,h][3]) for v,h in plist])
     M.cons([(bb[2],3)]+[(v,-comb(6-p,2)*sum(db[2,row[-1]][3] for row in db[3,h][0])) for v,h in plist])
 return M,N,total,bs,y,x,db
if __name__=='__main__':
 t=clock()
 M,N,total,bs,y,x,db=threes(3,int(sys.argv[2]),sys.argv[1])
 print('start',clock()-t)
 obj=[] if len(sys.argv)<4 else (total(0) if sys.argv[3]=='min' else weighted(total(0),-1))
 res=M.solve(obj)
 if res.success:
  for p in range(4):
   print('p',p,'N',sum(k*res.x[v] for v,k in total(p)).round(2),'b',res.x[bs.get(p,[])].round(2),'n by weight',[round(sum(float(res.x[v]) for v,k in N[p,r]),2) for r in range(7-p)],'defects',[round(sum(float(res.x[v])*k for v,k in y[p,r]),2) for r in range(6-p)])
 print('time',clock()-t,flush=True)

