from plusLP import *
def forcestar(lp,q,mode):
 t,u,b,y,z=q['t'],q['u'],q['b'],q['y'],q['z']
 C,N,UD,UT,LD,LT,ID,IT=[q[v] for v in ['C','N','UD','UT','LD','LT','ID','IT']]
 x,eq,le=q['x'],q['eq'],q['le']
 cw=q['cw'];n=t+u+b+y+z
 ca=q['ca'];na=q['na'];p=y+z
 for k,l in q['pairs']:
  if not l:continue
  # all compulsory flips without central label.
  ex=(k+l+p-5)*N(k,l)+UD(k,l)+UT(k,l)+sum(i*na(k,l,i) for i in range(b+1))
  E0=IT(k,l)-LT(k,l)
  if 'h'in mode:
   le((l+1)*E0,l*ex,'cost',k,l)
  if 'f'in mode:
   # feasible pairs (min deg surplus, maximum flips)
   # support mask family h selected distribution bound via rank r
   # N-rN low tail minimal to maximize flips, optimal truncated ball
   rr=n-5
   maxdeg=min(rr,l)
   for i in range(b+1):
    # min degree surplus per i is max(0,k+l+p+i-5), upper t+u+p+i-5
    vv=[]
    for r in range(1,rr+1):
     if r>t+u+p+i-5 or r<k+l+p+i-5:continue
     a=x('nr',k,l,i,r)
     vv.append((r,a))
    eq(na(k,l,i)-ca(k,l,i),sum((a for r,a in vv),E()),'allX',k,l,i)
   def Xr(r):
    return sum((x('nr',k,l,i,r) for i in range(b+1) if r<=t+u+p+i-5 and r>=k+l+p+i-5),E())
   eq(ex,sum(r*Xr(r) for r in range(1,rr+1)),'excess',k,l)
   from math import lcm
   den=lambda r:sum(comb(l,d) for d in range(min(l,r)+1))
   num=lambda r:sum(d*comb(l,d) for d in range(min(l,r)+1))
   M=lcm(*(den(r) for r in range(1,rr+1)))
   le(M*E0,sum(num(r)*(M//den(r))*Xr(r) for r in range(1,rr+1)),'forest',k,l)
 return locals()
def main(mode,func=forcestar,keys=None):
 ps=profiles0()
 if keys is None:keys=sorted({s for pair in ps for s in pair[:2]},reverse=True)
 ans={}
 for s in keys:
  if len(sys.argv)>2 and sum(s)!=int(sys.argv[2]):continue
  lp,q=split(*s);implied(lp,q,mode)
  j=func(lp,q,mode)
  r=lp.solve()
  ans[s]=-1 if r.status==2 else 1
  print(*s,ans[s],flush=True)
 clean=[p for p in ps if any(ans.get(s,0)<0 for s in p[:2])]
 print('excluded',len(clean),Counter(x.count(0)+x.count(1) for a,b,x in clean),flush=True)
if __name__=='__main__':main(sys.argv[1])

