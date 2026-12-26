from cytag import *
def subU(m):
 J=[(0,1),(1,2),(0,2),(2,3),(1,3),(0,3)][:m]
 n=max(k for j,k in J)+1
 V=[]
 for i,(j,k) in enumerate(J):
  for t,x,y in localW():
   row=[0]*n
   row[j]=x;row[k]=y
   V.append((3*i+t,*row))
 return V
def addcyc(s,T,X,Y):
 # forbid C6×C6 on ordinary cells.
 C=project
 P=set(w[:2]for w in T);Q=set(w[2:]for w in T)
 def cycles(A):
  res=[]
  for u in combinations(A,6):
   if len(construct.peel(u))==6:res.append(u)
  return res
 for x,y in product(cycles(P),cycles(Q)):
  if all(u+v in T for u,v in product(x,y)):s.add(*(-T[u+v]for u,v in product(x,y)))
def solve(m,n,mode,limit):
 L=subU(m);R=subU(n)
 s=Sat()
 H={a+b:s.var(True) for a,b in product(L,R)}
 s.add(*H.values())
 D=maskaxes(H)
 a=len(L[0]);b=len(R[0]);i0=range(a);j0=range(a,a+b)
 for w,x in H.items():
  F=[f for f in D[w] if f]
  if len(F)<5:s.add(-x)
  for G in combinations(F,len(F)-4):s.add(-x,*(v for o in G for v in o))
  s.phase(-x)
 for t in (L,R):
  if 'm'in mode:
   for w in t:s.add(*(H[w+y]for y in R)if t is L else (H[y+w]for y in L))
 # impulse if m n 3, support classes can be permuted independently.
 if 'i'in mode:s.add(*(x for w,x in H.items() if w[0]<3 and w[a]<3))
 if 's'in mode and m==n:
  for x,y in combinations(L,2):
   s.add(H[x+y],-H[y+x]);s.add(-H[x+y],H[y+x])
 Ts={}
 for p,q in product(combinations(i0,2),combinations(j0,2)):
  T=table(s,H,p+q);Ts[p+q]=T
  if 'b'in mode:forbid_box(s,T)
  if 'p'in mode:presence(s,T)
  if 'c'in mode and p[0]!=0 and q[0]!=a:addcyc(s,T,p,q)
 print('start',m,n,mode,len(H),sum(map(len,Ts.values())),len(Ts),s.n,s.m,s.elapsed(),flush=True)
 for j in range(400):
  if s.solve(limit)!=10:
   print("end",s.status,j,s.elapsed(),flush=True);return
  F=[w for w,v in H.items() if v in s.v]
  z=cut(s,Ts,2)
  if j%5==0:print("model",j,len(F),len(z),sum(z),s.elapsed(),flush=True)
  if not z:
   print("FOUND",len(F),construct.active_counts(F),construct.dimension(F),flush=True)
   Path('resW2full-'+str(m)+'-'+str(n)+mode+'-'+str(j)+'.json').write_text(json.dumps(F))
   return F
if __name__=="__main__":
 solve(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))

