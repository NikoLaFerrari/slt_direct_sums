from wang_two import *
def lift(F,n=3,k=3):
 R=[]
 for J,K in product(combinations(range(n),2),combinations(range(k),2)):
  for a,x,y,b,u,v in F:
   w=[0]*(n+k)
   w[J[0]]=x;w[J[1]]=y;w[n+K[0]]=u;w[n+K[1]]=v
   R.append(((J,a),(K,b),*w))
 return R
def rload(s):
 return list(map(tuple,json.loads(Path(s).read_text())))
def test(F,n=3,k=3):
 A=lift(F,n,k)
 L=construct.active_counts(A)
 print('data',n,k,len(A),L,'cores',[(t,len(c))for t,c in construct.projections(A,4)],flush=True)
 M=construct.Product(A,A).solve()
 print('joint',len(M),M.history[:8])
if __name__=="__main__":
 for p in sys.argv[1:]:
  F=rload(p)
  print(p,Counter((x[0],x[3])for x in F))
  test(F);test(F,4,4)

