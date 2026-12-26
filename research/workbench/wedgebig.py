from wedge import *
def gen(V,n):
 V=[w[:5]+(0,)*(n-5)for w in V]
 ids={};fs=[];scan=[]
 groups=list(combinations(range(n),4))
 for S in groups:
  T=sorted({project(w,S) for w in V})
  for p in T:
   r=len(ids)
   ids[S,p]=r
   scan.append(tuple(S))
   for j in range(4):fs.append([4*(r+T.index(q)-T.index(p))+j for q in T if q[:j]+q[j+1:]==p[:j]+p[j+1:] and q!=p])
 G=[]
 for w,L in boundary(V):
  alternatives=[]
  for h in range(5,n):
   for k in L:
    H=[]
    for S in groups:
     T=tuple(h if i==k else k if i==h else i for i in S)
     U=tuple(sorted(T));a=ids[S,project(w,S)];b=ids[U,project(w,U)]
     for j,i in enumerate(T):
      l=U.index(i)
      if a*4+j<=b*4+l:H.append((a*4+j,b*4+l))
    alternatives.append(H)
  G.append(alternatives)
 return ids,fs,G
def export(V,n,path):
 ids,fs,G=gen(V,n)
 with open(path,'w') as f:
  print(len(ids),len(G),len(G[0]),file=f)
  for L in fs:print(len(L),*L,file=f)
  for A in G:
   for H in A:print(len(H),*sum((list(p)for p in H),[]),file=f)
 print('size',len(V),len(ids),len(G),len(G[0]),flush=True)
if __name__=="__main__":
 V=data(sys.argv[1])
 export(V,int(sys.argv[2]),sys.argv[3])
 s=Path('wedgeexact.cpp').read_text()
 s=s.replace('int n,m;', 'int n,m,arity;').replace('cin>>n>>m;', 'cin>>n>>m>>arity;').replace('opts.resize(4*m)','opts.resize(arity*m)').replace('opts[4*j+t[j]]','opts[arity*j+t[j]]').replace('rng()%4','rng()%arity').replace('v+1+rng()%3)%4','v+1+rng()%(arity-1))%arity').replace('cout<<value','cout<<char(48+value)').replace('double temp=18', 'double temp=35')
 Path('wedgebig.cpp').write_text(s)
