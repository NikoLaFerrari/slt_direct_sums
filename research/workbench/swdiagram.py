from d2auto import *
sys.path.insert(0,"project/search")
import switch_graphs as sw
def one():
 P=sw.one_switch()
 R=sorted((a,x,z)for a,x,z in P if a==0 or a==2 and z==0)
 # Order (A,X_i,Z,X_not)
 H=sorted(sw.expand(P,1))
 def repr0(w):
  (i,a),x,y,z=w
  h=s=int(a==1 or(a==2 and z==1))
  r=R.index((1-a if s and a<2 else a,x+y,1-z if s and z<2 else z))
  return r,(0,i+1,3,2-i),h
 Ed={}
 for row in H:
  u,p,h=repr0(row)
  for col in H:
   v,q,k=repr0(col)
   I=[i for i in range(4)if row[i]!=col[i]]
   if len(I)!=1:continue
   j=I[0];a=p.index(j)
   e=(u,a,v,tuple(q.index(i)for i in p))
   inv0=(v,q.index(j),u,tuple(p.index(i)for i in q))
   Ed[min(e,inv0)]=k^h
 # filter to a minimal cover of the 24 moves
 edges=sorted(Ed)
 def cover(E):
  return {(i,j)for i,j,y,p in E}|{(y,p[j])for i,j,y,p in E}
 for e in sorted(Ed,key=lambda e:(e[0]!=e[2],e[1])):
  if len(cover(set(edges)-{e}))==3*len(R):edges.remove(e)
 return R,edges,Ed
if __name__=="__main__":
 R,E,D=one()
 print(R,len(E),flush=True)
 C,T,line=construct(4,E)
 print(line,'test',coarse(C,4,T,2),flush=True)
 for h in range(3):
  st=time.monotonic()
  ans,dep,_,stats=attempt2(C,4,T,2,70,200)
  print(dep,stats,time.monotonic()-st,flush=True)
  if ans:
   print("success",ans[0].sizes())
   export(ans[0],4,T,2,E,line,f'success-4-{T}-h1.json')
   break
