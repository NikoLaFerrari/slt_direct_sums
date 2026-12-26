from sixpivot import *
M,mat,b,tags,add,right=make('p5')
inv={v:k for k,v in M.varmap.items()}
spec=defaultdict(list)
for i,t in enumerate(tags):
 if t==('build',35):
  k=inv[mat.indices[mat.indptr[i+1]-1]][0]
  tags[i]=(t[0],k)
 spec[tags[i]].append(i)
def test(omit,verbose=False):
 v=[k not in omit for k in tags]
 w=lin(np.ones(sum(v)),A_ub=add[:,v],b_ub=right,method='highs-ds',options={'threads':1})
 print('test',omit,w.status,w.fun,flush=True)
 if verbose and w.success:
  print(Counter(k for k,l in zip([q for q in tags if q not in omit],w.x) if l>1e-8))
 return w.success
print(Counter(tags))
omit=[('build',45),('build',46)]
test(omit,True)
for k in [('build','T'),('build',42),('build',41),('build',53),('build',56),('build',55),('projhard',74),('local5',159),('local5',156),('local5',163),('local5',155),('local5',157),('local5',152),('local5',149),('local5',150)]:
 if test(omit+[k]):omit.append(k)
test(omit,True)
