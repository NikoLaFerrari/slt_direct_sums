from compressbits import *
def private(path='ap3-44334-379131.out'):
 return decode(Path(path).read_text().splitlines()[-1])
def groupsolve(H):
 P=sorted(ports(H,3));B=list(portdata(H,P));m=Packed(H)
 n=len(P)
 opts={}
 for j in range(1,1<<n):
  I=[i for i in range(n)if j>>i&1]
  L=merged([B[i] for i in I])
  if all(P[i][0][P[i][1]] not in L[P[i][1]] for i in I):
   M=m.aut(L)
   if m.valid(M):opts[j]=(M,L)
 def find(need,space,M):
  if not need:yield [];return
  if not space:return
  low=need&-need
  for j in sorted(opts,key=int.bit_count,reverse=True):
   if j&low and j&need==j and m.valid(M|opts[j][0]):
    for rest in find(need^j,space-1,M|opts[j][0]):yield [j]+rest
 return opts,find
def checkprivate(H,G=None):
 if G is not None:H=compress(expand(H,G))
 print('n',len(H),[len(set(c))for c in zip(*H)],construct.active_counts(list(H)),construct.dimension(H),len(list(ports(H,3))),flush=True)
 assert not list(ports(H,3))
 assert construct.dimension(H)==3
def simplemin(H):
 P=sorted(ports(H,3));B=list(portdata(H,P))
 opts,fn=groupsolve(H)
 for k in range(1,len(P)+1):
  t=next(fn((1<<len(P))-1,k,0),None)
  if t is not None:break
 G=[opts[x][1] for x in t];print('merged',t,len(G),G,flush=True)
 checkprivate(H,G)
 return G
def show(H,G):
 A=maskaxes({w:w for w in H})
 for i in [2,3]:
  nas=[]
  for w,N in sorted(A.items()):
   if not N[i] and not any(w[i]not in g[i] and all(w[j] in g[j]for j in range(5)if i!=j)for g in G):
    nas.append(''.join(map(str,w)))
  print(i,len(nas),nas)
if __name__=="__main__":
 H=private();G=simplemin(H);show(H,G)

