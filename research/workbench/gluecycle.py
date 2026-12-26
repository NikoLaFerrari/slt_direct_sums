from gluepermute import *
def circle(H,p,q,axis,n=3,zero={0,1}):
 w,i=p;v,j=q
 assert axis[i]==j
 P=tuple(range(len(w)));seq=[P]
 for _ in range(n-1):seq.append(tuple(axis[r]for r in seq[-1]))
 if tuple(axis[r]for r in seq[-1])!=P:return
 C=list(map(set,zip(*H)));labels={}
 def root(x):
  if x not in labels:labels[x]=x
  y=x
  while y!=labels[y]:y=labels[y]
  labels[x]=y
  return y
 def join(x,y):labels[root(x)]=root(y)
 for s in range(n):
  t=(s+1)%n
  for a in range(len(P)):
   r=axis[a]
   if a in zero:join((s,a,0),(t,r,0))
   if a!=i:
    if a in zero and (w[a]==0)!=(v[r]==0):return
    join((s,a,w[a]),(t,r,v[r]))
  if root((s,i,w[i]))==root((t,j,v[j])):return
 def lift(u,t):return tuple(root((t,r,u[r]))for r in seq[t])
 T={lift(u,t)for u in H for t in range(n)}
 D=[{x:j for j,x in enumerate(sorted(set(c), key=lambda x:x[2]!=0 if k in zero else False))}for k,c in enumerate(zip(*T))]
 F={tuple(d[x]for d,x in zip(D,z))for z in T}
 if any(sum(x[2]==0 for x in D[j])!=1 for j in zero):return
 return F
def outputs(H,p,only=True):
 W=set()
 for w in H:
  if not w[0]*w[1]:continue
  if w[0]==2 and all((1,)+w[1:] in H for v in [0]):continue
  for axis in axes():
   if axis[0]==1 and w[1]==2 and (w[0],1)+w[2:] in H:continue
   if axis[0]==0 and w[0]==2 and (1,)+w[1:] in H:continue
   if axis[0]==0 and w[0]==2 and not only:continue
   if (axis,w[1-axis[0]],w[2:])in W:continue
   W.add((axis,w[1-axis[0]],w[2:]))
   yield w,axis
def main(H):
 p=next(t for t in ports(H)if t[1]==0);L=[];total=0
 for w,axis in outputs(H,p):
   q=w,axis[0];total+=1
   T=attach(H,p,H,q,axis)
   if not T or any(t for a,t in sizes(T).values()):continue
   for n in (3,4,6):
    F=circle(H,p,q,axis,n)
    if not F:continue
    c=tuple(t for a,t in sizes(F).values())
    if not sum(c):
     U=list(ports(F));d=tuple(t for a,t in projtest(F,U).values())
     print("PASSED",axis,w,n,len(F),len(U),d,flush=True)
     if not sum(d):
      Path("gluecycle_ok.json").write_text(json.dumps(sorted(F)))
      print("FOUND",flush=True);return
    L.append((sum(c),c,axis,w,n))
    if n==3:break
 print(total,sorted(L)[:4],flush=True)
if __name__=="__main__":
 for p in sys.argv[1:]:
  H=decode(Path(p).read_text().splitlines()[-1])
  main(H)
