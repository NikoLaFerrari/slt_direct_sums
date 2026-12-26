from trialauto import *
import json
from pathlib import Path
import itertools as it
def construct(n,edges):
 line="0 0 "+" ".join(f"{i}.{j}.{k}."+"".join(map(str,p))for i,j,k,p in edges)
 C,_,T=readmulti(line)
 return C,T,line
def matrices(n):
 p=list(it.permutations(range(n)))
 return {(i,j):[q for q in p if q[i]==j and (i!=j or inv(q)>=q)]for i in range(n)for j in range(n)}
def coarse(C,n,T,d):
 A=set(U for j in range(T)for U in combinations(range(j*n,j*n+n),d+1))
 comps,L=cmpts(C,A)
 while A:
  good={k for k,M in L.items()if any(a in A and b in A for a,b in M)}
  B={u for u in A if all(comps[u,j]in good for j in u)}
  if len(A)==len(B):return len(B)
  A=B
 return 0
def nets(n,d,T,N,offset=0):
 M=matrices(n);k=2*d-1
 for step in range(N):
  E=[];ends=list(product(range(T),range(k)))
  random.shuffle(ends)
  while ends:
   v,i=ends.pop()
   if ends and random.randrange(100)>offset:
    w,j=ends.pop()
   else:w,j=v,i
   p=random.choice(M[i,j])
   E.append((v,i,w,p))
  yield E
def export(net,n,T,d,edges,line,out):
 rec=dict(n=n,T=T,d=d,edges=edges,line=line,tokens=net.V,maps=net.E)
 Path(out).write_text(json.dumps(rec,indent=2))
def search(n,T,d,N,off=0,limit=1):
 t0=time.monotonic();counts=Counter();seen=0
 for step,edges in enumerate(nets(n,d,T,N,off)):
  C,W,line=construct(n,edges)
  if W!=T or coarse(C,n,T,d):continue
  t=attempt2(C,n,T,d,30,30)
  ans,dep,_,st=t
  counts[dep]+=1
  if ans:
   print("found",n,T,step,round(time.monotonic()-t0,2),line,len(ans[0].V),flush=True)
   export(ans[0],n,T,d,edges,line,f'success-{n}-{T}-{step}.json')
   seen+=1
   if seen>=limit:break
 print(n,T,d,counts,step,round(time.monotonic()-t0,2),flush=True)
if __name__=="__main__":
 search(*map(int,sys.argv[1:]))
