from quicksolver import *
def data(p):
 return list(map(tuple,json.loads(next(Path('.').glob('rank2-'+p+'-*.json')).read_text())))
def search(p,q,mode,limit):
 A=data(p);B=data(q)
 s=Sat()
 R={x+y:s.var(True) for x in A for y in B}
 s.add(*R.values())
 for v in R.values():s.phase(-v)
 ag=tuple(range(4));bg=tuple(range(4,8))
 mindegree(s,R,5,(ag,bg))
 print(p,q,"m",s.n,s.m,"time",s.elapsed(),flush=True)
 Ts={}
 for a,b in product(combinations(ag,2),combinations(bg,2)):
  T=table(s,R,a+b)
  Ts[a+b]=T
  if 'b' in mode:forbid_box(s,T)
  if 'p' in mode:presence(s,T)
  if 'g' in mode:
   # diagonal greedy: optional attention to balanced projections
   s.add(*(-v for v in T.values()))
 print(p,q,"m",s.n,s.m,"time",s.elapsed(),flush=True)
 for trial in range(300):
  if s.solve(limit)!=10:
   print(p,q,"halt",s.status,trial,s.elapsed(),flush=True);return
  F=[w for w,v in R.items() if v in s.v]
  z=cut(s,Ts,1)
  print(p,q,trial,len(F),len(z),sum(z),s.elapsed(),flush=True)
  if not z:
   print("FOUND",len(F),construct.active_counts(F),construct.dimension(F),flush=True)
   Path('candidate-couple-'+p+q+str(trial)+'.json').write_text(json.dumps(F))
   u=construct.Product(F,F).solve()
   u.report()
   if u:return
   s.add(*(-R[w] for w in F))
if __name__=="__main__":search(*sys.argv[1:4],int(sys.argv[4]))
