from puncture import *
import itertools as it
def relabels(q):
 return [tuple([0]+list(z))for z in it.permutations(range(1,2*q-1),q-1) if sorted(t for t in z if t>=q)==list(t for t in z if t>=q) and sorted(t for t in z if t>=q)==list(range(q,q+len([t for t in z if t>=q])))]
def try_two(Y):
 best=10000;n=0;good=0;f={}
 for r in it.permutations(range(3)):
  for rr in product(relabels(3),repeat=3):
   V=[tuple(rr[i][t[j]]for i,j in enumerate(r)) for t in Y]
   U=sorted(set(Y)|set(V))
   if len(U)==len(Y)or construct.peel(U):continue
   n+=1
   ans=[(i,*v)for i,W in enumerate([Y,V])for v in W]
   proj=list(construct.projections(ans,3))
   if not proj:
    print('SUCCESS',r,rr,len(ans),construct.active_counts(ans),flush=True);Path('glued.json').write_text(json.dumps(ans));return
   if sum(len(c) for s,c in proj)<best:
    best=sum(len(c)for s,c in proj);print("best",best,len(U),r,rr,flush=True)
 print(n)
if __name__=="__main__":try_two(Y)

