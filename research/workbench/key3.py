from sixpivot import *
M,mat,b,tags,add,right=make('p5')
inv={v:k for k,v in M.varmap.items()}
v=[t not in [('build',45),('build',46)] for t in tags]
w=lin(np.ones(sum(v)),A_ub=add[:,v],b_ub=right,method='highs-ds',options={'threads':1})
for i,c in zip([i for i,b in enumerate(v) if b],w.x):
 if c>1e-8 and tags[i]==('build',35):
  k=inv[mat.indices[mat.indptr[i+1]-1]][0]
  if k!='T':continue
  start=mat.indptr[i];stop=mat.indptr[i+1]
  L=[(inv[j],int(val)) for j,val in zip(mat.indices[start:stop],mat.data[start:stop])]
  print(c,len(L),L[:5],L[-2:],flush=True)
