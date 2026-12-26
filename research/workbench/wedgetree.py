from wedge import *
def export2(V,path,n=6):
 ids,fs,G=index(V)
 with open(path,'w') as f:
  print(len(ids),len(G),file=f)
  for L in fs:print(len(L),*L,file=f)
  for w,L in boundary(V):
   for k in L:
    H=[]
    for S in combinations(range(6),4):
     T=tuple(5 if i==k else k if i==5 else i for i in S)
     U=tuple(sorted(T));a=ids[S,project(w,S)];b=ids[U,project(w,U)]
     for j,i in enumerate(T):
      l=U.index(i)
      if a*4+j<=b*4+l:H.append((a*4+j,b*4+l))
    print(len(H),*sum((list(p)for p in H),[]),file=f)
 print('size',len(V),len(ids),len(G),flush=True)
if __name__=="__main__":
 V=data(sys.argv[1] if len(sys.argv)>1 else 'nodual1105.jsonl')
 export2(V,sys.argv[2] if len(sys.argv)>2 else 'wedgetree.dat')
