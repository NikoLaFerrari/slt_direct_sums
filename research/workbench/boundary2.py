from quicksolver import *
def tryit(q,known=True):
 M=Sat()
 R={w:M.var(True) for w in product(range(q),repeat=4)}
 mindegree(M,R,3)
 for w,v in R.items():M.phase(-v)
 A=maskaxes(R)
 for w,v in R.items():
  if w[:2]==(0,0):
   if known:M.add(v if max(w)<=1 else -v)
   for L in A[w]:M.add(-v,*L)
 M.add(R[0,0,0,0])
 for i in [0,1]:
  M.add(R[tuple(int(j==i)for j in range(4))])
 Ts={}
 for keep in combinations(range(4),3):
  T=table(M,R,keep)
  Ts[keep]=T;forbid_box(M,T);presence(M,T)
  if q<=4:
   from pure_support import cycles
   pats=cycles((q,q))
   for i in range(3):
    for c in pats:
     for e in combinations(range(q),2):
      M.add(*(-T[x[:i]+(a,)+x[i:]] for x in c for a in e))
 for i in range(1000):
  if M.solve(80000)!=10:
   print(q,M.status,i,M.elapsed(),flush=True);return
  bad=cut(M,Ts,2)
  if not bad:
   V={w for w,s in R.items() if s in M.v}
   print('success',q,i,len(V),construct.dimension(V),construct.active_counts(list(V)),M.elapsed())
   Path(f'interior{q}.json').write_text(json.dumps(sorted(V)));return V
  if i%50==0:print(i,bad,M.elapsed(),flush=True)
if __name__=="__main__":
 tryit(int(sys.argv[1]))
