from exception import *
def face(lp,q,v,mode):
 t,b,p,c,labels,partner,plabel=[q[k] for k in ['t','b','p','c','labels','partner','plabel']]
 x,le,eq=q['x'],q['le'],q['eq']
 crit=q['crit'];stats=q['stats'];sig=q['sig']
 H=q['H'];R=v['H'];K=q['K'];J=q['J']
 for k in K:
  r=t-k
  eq(H(k,0,0,0,0),R(r,0,0,0,0),'mirror',k)
  items=[]
  for i in range(b+1):
   s=b-i
   for a,w in q['opts'](k,i):
    # inactive: s bits + r-a disjoint + c pure + 1-w extra
    assert s+r-a+c+1-w==3
    F=crit(k,i,a,w)
    key=(k,i,a,w)
    M=[x("M",*key,j) for j in range(s+1)]
    items.append((key,M))
    le(M[s],F,'M max',key)
    le(M[0],H(k,0,0,0,0),'cover',key)
    for j in range(s+1):
     if j:
      le((s+1-j)*M[j-1],j*M[j],'faces down',key,j)
      le(j*M[j],(b+1-j)*M[j-1],'faces up',key,j)
     # forced face, at least one sign pattern × all inactive bits
     # when active stars >0 can realize all signs by following moves along
     # active stars or project the graph. Use only a=1.
     maxd=r if a<=1 else r-a
     maxf=min(c,2)
     for d,f,e in product(range(maxd+1),range(maxf+1),range(2-w)):
      if j+d+f+e>3 or f+e>2 or (a>0 and d>r-a and f+e):continue
      # tags = all pure c and optional extra. Need monomial min dims per f,e
      if c+1-w>2 and f+e>0:continue
      val=comb(maxd if f+e==0 else r-a,d)*comb(c,f)
      le(val*M[j],R(r,j,d,f,e),'forced',key,j,d,f,e)
    # critical incidence bound
    for m in range(2 if i else 1):
     base=i*M[s] if m else M[0]
     fac=i if m else 1
     Y=E()
     for (h,j,d,f,e),vv in q['h'].items():
      if h!=k or j!=m:continue
      z=x('cap',*key,m,d,f,e)
      le(z,vv,'cap h',key,m,d,f,e)
      if (not f or plabel) and (not e or labels):
       le(z,comb(k,d)*comb(p,f)*(plabel-1)**f*(labels-1)**e*base,'cap marks',key,m,d,f,e)
      Y+=z
     def counts(a0,m0):return m0[i] if m else (a0[i],)
     threshold={z for (a0,_,m0) in sig for z in counts(a0,m0) if z}
     for w0 in threshold:
      le(fac*F,stats(k,lambda v,z,m:sum(max(0,l-w0) for l in counts(v,m)))+w0*Y,'marked',key,m,w0)
 return locals()
def both(t,b,p,c,mode='',l=0,h=0,y=0,z=0,p1=0,p2=0):
 lp,q=extra(t,b,p,c,mode,l,y,p1)
 _,v=extra(t,b,c,p,mode,h,z,p2,lp,1)
 if 'f'in mode:
  face(lp,q,v,mode);face(lp,v,q,mode)
 return lp,q,v
def ek():
 yield from (k for k in keys() if k[3]<=1 and not (k[3]==1 and k[1]>=3 and k[2]==0))
def run2(mode,params,func=both):
 for t,b,p,c in ek():
  print(t,b,p,c,end='  ',flush=True)
  for cfg in params:
   lp,q,v=func(t,b,p,c,mode,*cfg)
   print(lp.solve().status,end=' ',flush=True)
  print(flush=True)
if __name__=='__main__':run2(sys.argv[1],[(),(4,4,2,2,5,5),(3,3,2,2,5,5),(3,3,3,3,5,5),(2,3,3,2,5,5)])
