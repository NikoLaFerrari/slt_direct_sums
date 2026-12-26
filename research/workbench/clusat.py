from cluster import *
from arbsparse import Sat
def instance(ops="",n=0):
 G,A,S,Q,D=cluster()
 U=[set(a)|set(s) for a,s in zip(A,S)]
 if 'a'in ops:
  for z,L in enumerate(U):
   verts=sorted(set(chain(*(G[e]for e in L))))
   if 'r'in ops:verts=[x for x in verts if x]
   verts+=list(range(6,6+n))
   lim=5 if 'v'in ops else 10
   H=set(G[e] for e in L)
   for i,j in combinations(verts,2):
    if (i,j) not in H and (n==0 or i<lim or j<lim or j>=6):
     L.add(len(G));G.append((i,j))
 assert not r.palette(G,{(e,z)for z,V in enumerate(U) for e in V})[0]
 return G,U,Q
def optimize(gs,ks,perm,ops='',steps=200,lim=15000,label=''):
 G,A,Q=gs;K,B,U=ks;B=[B[i]for i in perm];U=[U[i]for i in perm]
 h=Graph(G);l=Graph(K);F=Pair(h,l)
 s=Sat();E=defaultdict(list);cells=[]
 for z in range(len(perm)):
  W={p:s.var(True) for p in product(A[z],B[z])}
  cells.append(W)
  for p,v in W.items():
   E[p].append(v)
   for d,gr,Y in [(0,h,U[z]),(1,l,Q[z])]:
    for k,L in enumerate(F.N[d][p]):
     if gr.E[p[d]][k] or p[1-d] not in Y:s.add(-v,*(W[u]for u in L if u in W))
   if 'n'in ops:s.phase(-v)
  for e in Q[z]:s.add(*(W[e,f]for f in B[z] if 0 in K[f]))
  for f in U[z]:s.add(*(W[e,f]for e in A[z] if 0 in G[e]))
 D={p:s.var(True) for p in E}
 for p,v in D.items():
  s.add(-v,*E[p])
  for x in E[p]:s.add(-x,v)
 if 's'in ops:
  for e,f in E:s.add(-D[e,f],D[f,e])
 if 'f'in ops:
  for z in range(len(perm)):
   for e,f in cells[z]:s.add(-cells[z][e,f],cells[perm[z]][f,e])
 P=[]
 for p in E:
  for d,gr in enumerate((h,l)):
   for k,x in enumerate(gr.E[p[d]]):
    if x==0:
     v=s.var();s.add(-v,D[p])
     for u in F.N[d][p][k]:
      if u in E:s.add(-v,-D[u])
     P.append(v)
 s.add(*P)
 best=100000
 for j in range(steps):
  if s.solve(lim)!=10:break
  W={p for p,x in D.items() if x in s.v}
  R=F.peel(W)
  if len(R)<best:best=len(R)
  if not R:
   print("FOUND",perm,ops,j,s.elapsed(),len(W),label,flush=True)
   C=sorted((e,f,z)for z,cell in enumerate(cells)for (e,f),v in cell.items() if v in s.v)
   print(G,K,C,flush=True)
   print(r.graph_counts(G,K,C),flush=True)
   Path('clus-good-'+label+'.json').write_text(json.dumps((G,K,C,list(map(sorted,Q)),list(map(sorted,U)))))
   return C
  for k in range(2 if len(R)<100 else 1):
   Y=F.minimal(R)
   s.add(*(-D[p] for p in Y))
 print('end',label,perm,ops,best,j,s.status,s.elapsed(),flush=True)
 return False
if __name__=="__main__":
 for op in sys.argv[1:]:
  n=int(op[0]);gs=instance(op,n)
  for perm in [(0,1,2),(0,2,1)]:
   if optimize(gs,gs,perm,op,500,5000,label=op):break

