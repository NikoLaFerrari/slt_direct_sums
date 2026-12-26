from duo import *
def budget(s,r,verbose=False):
 lp,q=split(*s)
 t,u,b,y,z=s; _,v,c,i,j=r
 assert i+j==2 and sum(s)==6
 K=q['KS'];L=q['LS'];J=q['JS'];x,le,eq=lp.x,lp.le,lp.eq
 D=2**i*3**j
 Qstar=0;Qother=0
 # all tags connected for 3-valued or binary
 eq(q['gsums'](lambda i,*rr:int(i==0 and sum(rr)==1)),2*(t+u)+2*y+3*z,'connected') if not z else None
 eq(q['gsums'](lambda i,*rr:int(i==1 and sum(rr)==0)),b,'bits')
 for k in K:
  for a in range(3):
   ca=sum(q['cw'](k,l,i,a) for l in L for i in range(b+1))
   if not ca:continue
   M=x('M',k,a)
   le(M,ca,'M cost',k,a)
   le(M,comb(t,k),'M cap',k,a)
   if D<9 and a>1:le(M,0,'no square')
   if k+a==t-1:Qstar+= [1,3,6][a]*M
   else:Qother+=[1,3,6][a]*M
   for l in L:
    MA=x('MA',k,l,a)
    cals=sum(q['cw'](k,l,i,a) for i in range(b+1))
    le(cals,MA,'M lift',k,l,a)
    for d0 in range(1,5):
     base=0;tail=E()
     for j in J:
      for d,e,f,h in q['terms'][k,l,j]:
       if d+e+f+j>=d0:tail+=h
       else:base+=comb(k,d)*comb(l,e)*elem(q['pv'],f)*comb(b,j)*comb(u,l)
     le(MA,base*M+tail,'M basis',k,l,a,d0)
  for l in L:
   H=sum(x('M',k,a) for a in range(3) if any(q['cw'](k,l,i,a) for i in range(b+1)))
   for d0 in range(1,5):
    base=0;tail=E()
    for j in J:
     for d,e,f,h in q['terms'][k,l,j]:
      if d+e+f+j>=d0:tail+=h
      else:base+=comb(k,d)*comb(l,e)*elem(q['pv'],f)*comb(b,j)*comb(u,l)
    le(q['C'](k,l),base*H+tail,'M total',k,l,d0)
 le(Qstar,t*D,'star')
 le(Qother,(2*v+c)*D,'other')
 return lp,q,Qstar,Qother
def go(s,r):
 lp,q,q1,q2=budget(s,r)
 V=sum(q['N'](k,l) for k,l in q['pairs'])
 res=lp.solve(-V)
 if res.status==2:return -1
 return int(-res.fun*100)/100
if __name__=='__main__':
 pairs=Counter()
 for a,b in shapes():
  for s,r in ((a,b),(b,a)):
   if sum(s)==6:pairs[s,r]+=1
 exc=0
 for (s,r),n in sorted(pairs.items(),reverse=True):
  v=go(s,r);exc+=n*(v<0)
  print(*s,*r,n,v,flush=True)
 print('excluded marginal',exc)

