from mincore import *
import itertools
from functools import lru_cache
def data(path='nodual1105.jsonl'):
 if path.endswith('.jsonl'):R=decode(json.loads(open(path).read().splitlines()[-1]))
 else:R=list(map(tuple,json.loads(open(path).read())))
 V=kcore(R,4);return sorted(w+(0,) for w in V)
def boundary(V):
 D=maskaxes({w:w for w in V})
 return [(w,[i for i in range(5) if D[w][i]]) for w in V if sum(map(bool,D[w]))==4]
def index(V):
 ids={};fs=[];scan=[]
 for S in combinations(range(6),4):
  T=sorted({project(w,S) for w in V})
  for p in T:
   r=len(ids)
   ids[S,p]=r
   scan.append(tuple(S))
   for j in range(4):fs.append([4*(r+T.index(q)-T.index(p))+j for q in T if q[:j]+q[j+1:]==p[:j]+p[j+1:] and q!=p])
 G=[]
 for w,L in boundary(V):
  alternatives=[]
  for k in L:
   H=[]
   for S in combinations(range(6),4):
    T=tuple(5 if i==k else k if i==5 else i for i in S)
    U=tuple(sorted(T));a=ids[S,project(w,S)];b=ids[U,project(w,U)]
    for j,i in enumerate(T):
     l=U.index(i)
     if a*4+j<b*4+l:H.append((a*4+j,b*4+l))
   alternatives.append(H)
  G.append(alternatives)
 return ids,fs,G
def export(V,path):
 ids,fs,G=index(V)
 with open(path,'w') as f:
  print(len(ids),len(G),file=f)
  for L in fs:print(len(L),*L,file=f)
  for A in G:
   for H in A:print(len(H),*sum((list(p)for p in H),[]),file=f)
 print('size',len(V),len(ids),len(G),flush=True)
if __name__=="__main__":
 V=data(sys.argv[1] if len(sys.argv)>1 else 'nodual1105.jsonl')
 export(V,sys.argv[2] if len(sys.argv)>2 else 'wedge.dat')
