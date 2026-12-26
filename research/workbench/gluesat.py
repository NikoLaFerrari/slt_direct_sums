from gluecheck import *
def cap(sat,vs,k):
 if k==0:
  for v in vs:sat.add(-v)
  return
 prev=[]
 for v in vs:
  seen=[sat.var()for i in range(k)]
  sat.add(-v,seen[0])
  for i,t in enumerate(prev):
   sat.add(-t,seen[i])
   if i+1<k:sat.add(-t,-v,seen[i+1])
   else:sat.add(-t,-v)
  prev=seen
def lex(H):
 C=[{v:i for i,v in enumerate(sorted(set(c)))}for c in zip(*H)]
 return {tuple(u[v]for u,v in zip(C,w))for w in H}
def build(start,widths,k=4,l=8,cube=True):
 assert all(max(c)<m for c,m in zip(zip(*start),widths))
 s=Sat()
 H={w:s.var(True) for w in product(*(range(d)for d in widths))}
 for w,N in maskaxes(H).items():
  z=H[w];s.phase(z if w in start else -z)
  for j,G in enumerate(N):
   if j<2 or w[0]*w[1]:s.add(-z,*G)
 cap(s,[H[w]for w in start],k)
 cap(s,[z for w,z in H.items()if w not in start],l)
 Ts={}
 for j in range(5):
  U=tuple(i for i in range(5) if i!=j)
  T=table(s,H,U);Ts[U]=T
  for v in T.values():s.p.stdin.write(f'2147483645 {v}\n')
  if cube:forbid_box(s,T)
  presence(s,T)
 for i in range(2):
  for v in range(1,widths[i]):
   for t in range(1,widths[1-i]):
    for w,z in H.items():
     if w[i]!=v or w[1-i]!=t:continue
     s.add(-z,*(h for u,h in H.items()if u[i]==v and u[1-i] not in(0,t)))
 return s,H,Ts
def solve(seed,ww,k,l,tm=50):
 start=lex(decode(Path(seed).read_text().splitlines()[-1]))
 s,H,Ts=build(start,list(map(int,ww)),int(k),int(l))
 print('start',ww,k,l,s.n,s.m,s.elapsed(),flush=True)
 for j in range(3000):
  if s.solve(7000)!=10:
   print("end",s.status,j,s.elapsed(),flush=True);return
  G={w for w,z in H.items() if z in s.v}
  assert len(start-G)<=int(k) and len(G-start)<=int(l)
  check(G)
  bad=cut(s,Ts,1)
  if not bad:
   print('found',len(G),construct.active_counts(list(G)),s.elapsed(),flush=True)
   Path(f"gluesol-{ww}-{k}-{l}.json").write_text(json.dumps(sorted(G)))
   return G
  if j%35==0:print("step",j,bad,s.elapsed(),flush=True)
  if s.elapsed()>float(tm):return
if __name__=="__main__":
 random.seed(9182)
 for k in sys.argv[3:]:
  if solve(sys.argv[1],sys.argv[2],*k.split('/')):break
