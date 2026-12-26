from sixreduce import *
import inspect
class Tracked(Model):
 def __init__(self):
  super().__init__();self.tags=[[],[]]
 def cons(self,row,rhs=0,eq=False):
  f=sys._getframe(1+int(eq))
  self.tags[int(eq)].append((f.f_code.co_name,f.f_lineno))
  super().cons(row,rhs,eq)
import sixreduce
sixreduce.Model=Tracked
def make(mode='p5',extra=True):
 M,N,y,total=build(mode)
 mats=[];rhs=[];tags=[]
 for q,(a,b,v,bs) in enumerate(M.tables):
  mat=sparse.coo_matrix((v,(a,b)),shape=(len(bs),len(M.bounds))).tocsr()
  mat.sum_duplicates();mat.eliminate_zeros()
  mats.append(mat);rhs.extend(bs);tags+=M.tags[q]
  if q:mats.append(-mat);rhs.extend([-v for v in bs]);tags+=M.tags[q]
 mat=sparse.vstack(mats).tocsr()
 b=np.array(rhs)
 add=sparse.vstack([-mat.T,b.reshape(1,-1)]).tocsr();right=np.zeros(mat.shape[1]+1);right[-1]=-1
 return M,mat,b,tags,add,right
def show(mode,banned=None):
 M,mat,b,tags,add,right=make(mode)
 print(Counter(tags).most_common(10),flush=True)
 f=np.ones(len(b))
 if banned:
  for i,t in enumerate(tags):
   if t in banned:f[i]=1e6
 r=lin(f,A_ub=add,b_ub=right,method='highs-ds',options={'threads':1})
 print(r.status,r.fun)
 if not r.success:return
 totals=defaultdict(list)
 for i,c in enumerate(r.x):
  if c>1e-8:totals[tags[i]].append(c)
 print({t:(len(z),round(float(sum(z)),3)) for t,z in totals.items()})
 return M,mat,b,tags,add,right,r.x
if __name__=='__main__':show(sys.argv[1])
