from quicksolver import *
def enforce(s,H,R,rounds=0):
 D=maskaxes(H)
 for w,v in H.items():
  for i,N in enumerate(D[w]):
   if i in (0,2) and w[i+1]==0:continue
   s.add(-v,*N)
  s.phase(-v)
 s.add(*H.values())
 if rounds:
  step={v:v for v in H.values()}
  for j in range(rounds):
   ns={}
   for w,v in H.items():
    use=[s.any(step[x] for x in N)for N in D[w]]
    if j+1==rounds:s.add(-step[v],*(-x for x in use))
    else:
     l=s.var()
     s.add(-step[v],l,*(-x for x in use))
     ns[v]=l
   step=ns
def four(a,x,b,y,mode="",lim=100000):
 s=Sat()
 name=f"{a}{x}{b}{y}"+mode
 H={w:s.var(True) for w in product(range(a),range(x),range(b),range(y))}
 s.add(H[0,1,0,1])
 for w,v in H.items():
  if w[0] and w[1:]==(0,0,1):s.add(-v)
 s.add(H[0,0,0,1])
 enforce(s,H,4,0)
 if 'u'in mode:
  for w,v in H.items():
   if w[1]==0 and w[0]!=0:s.add(-v)
 if 'v'in mode:
  for w,v in H.items():
   if w[3]==0 and w[2]!=0:s.add(-v)
 if 'b'in mode:forbid_box(s,H)
 if 's'in mode:
  for w,v in H.items():s.add(-v,H[w[2:]+w[:2]])
 if 'f'in mode:
  for i in [0,2]:
   for k in range(a if i==0 else b):
    s.add(*(v for w,v in H.items()if w[i]==k))
 if 'x'in mode:
  for w,v in H.items():
   if w[1]==w[3]==0:s.add(-v)
 for j in range(500):
  if s.solve(lim)!=10:
   print('end',name,j,s.status,s.elapsed(),flush=True)
   break
  G={w for w,v in H.items()if v in s.v}
  P=construct.peel(G)
  if not P:
   print('found',name,len(G),construct.active_counts(list(G)),s.elapsed(),flush=True)
   Path('ts'+name+'.json').write_text(json.dumps(sorted(G)))
   return G
  if j%50==0:print('step',name,j,len(G),len(P),s.elapsed(),flush=True)
  for t in range(3):
   R=mini(P,1)
   s.add(*(-H[w]for w in R))
if __name__=="__main__":
 for dim in sys.argv[2:]:
  four(*map(int,dim),mode=sys.argv[1])
