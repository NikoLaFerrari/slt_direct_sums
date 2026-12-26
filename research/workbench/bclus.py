from quni import *
from arbsparse import Sat
def atmost(s,l,k):
 # recursively sort half and merge list
 if k>=len(l):return
 def tot(h):
  if len(h)<2:return h
  a=tot(h[:len(h)//2]);b=tot(h[len(h)//2:])
  r=[s.var() for i in range(min(k+1,len(h)))]
  for i in range(len(a)+1):
   for j in range(len(b)+1):
    if i+j and i+j<=len(r):
     s.add(*([-a[i-1]]if i else []),*([-b[j-1]]if j else []),r[i+j-1])
  return r
 s.add(-tot(l)[k])
def opt(g,h,p,k,steps=32,lim=15000,label='',sym=False,strict=False):
 G,A,Q=g;K,B,U=h;B=[B[i]for i in p];U=[U[i]for i in p]
 a,b=Graph(G),Graph(K);F=Pair(a,b)
 s=Sat();E=defaultdict(list);cells=[]
 for z in range(len(p)):
  W={v:s.var(True) for v in product(A[z],B[z])}
  cells.append(W)
  for q,v in W.items():
   E[q].append(v)
   for d,gr,Y in [(0,a,U[z]),(1,b,Q[z])]:
    for k0,L in enumerate(F.N[d][q]):
     if gr.E[q[d]][k0] or q[1-d] not in Y:s.add(-v,*(W[u]for u in L if u in W))
   s.phase(-v)
  for e in Q[z]:s.add(*(W[e,f]for f in B[z] if 0 in K[f]))
  for f in U[z]:s.add(*(W[e,f]for e in A[z] if 0 in G[e]))
 D={p:s.any(v)for p,v in E.items()}
 if sym:
  for z in range(len(p)):
   for e,f in cells[z]:s.add(-cells[z][e,f],cells[p[z]][f,e])
 if k:
  bad=[]
  for t,L in E.items():
   if len(L)==1:bad.append(L[0])
   else:
    x=s.var();bad.append(x)
    for v in L:s.add(-v,x,*(q for q in L if q!=v))
  atmost(s,bad,k)
 cap=sum(map(len,cells));last=D
 # required set if live for t rounds
 for j in range(steps):
  new={}
  for t,v in last.items():
   good=[s.any(last[x]for x in L if x in last)for L in F.arr[0][t]]
   if j+1==steps:s.add(-v,*(-u for u in good))
   else:
    q=s.var();new[t]=q
    s.add(-v,q,*(-u for u in good))
    if strict:
     s.add(-q,v)
     for b1 in good:s.add(-q,b1)
  last=new
 if s.solve(lim,cap=cap)!=10:
  print('end',label,k,sym,strict,s.status,s.elapsed(),flush=True)
  return None
 C=sorted((e,f,z)for z,cell in enumerate(cells)for (e,f),v in cell.items() if v in s.v)
 W=Counter((e,f)for e,f,z in C)
 label=label+'-'+str(k)+'-'+str(int(sym))
 print('ok',label,s.elapsed(),len(C),len(W),Counter(W.values()),flush=True)
 assert not Piece(G,K,set(C),Q,U).status(False)
 Path('clus-good-'+label+'.json').write_text(json.dumps((G,K,C,list(map(sorted,Q)),list(map(sorted,U)))))
 return label
def both():
 l=[list(qi(4,6))[i] for i in [0,2]]
 z=list(qi(5,7));l+=z[::3]
 best=500
 for i,j in [(0,0),(1,1),(1,0),(2,2),(3,3),(4,4),(5,5),(0,2),(1,2),(0,3),(1,3)]:
  for p in [(0,1,2),(0,2,1),(1,0,2),(2,1,0)]:
   if j>=len(l)or i>=len(l):continue
   g=extend(*l[i]);h=extend(*l[j])
   for sym in ([False,True]if i==j else [False]):
    lab=f'bc{i}{j}'+''.join(map(str,p))
    u=opt(g,h,p,None,steps=22,lim=2000,label=lab,sym=sym)
    if u:
     v=sum(n==1 for n in Counter((e,f)for e,f,z in readbase(u).C).values())
     for k in [v-10,v*3//4,v*2//3]:
      opt(g,h,p,k,steps=30,lim=5000,label=lab,sym=sym)
if __name__=="__main__":both()

