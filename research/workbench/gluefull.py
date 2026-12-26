from gluecycle import *
def initial(n=2):
 H=decode(Path('rep4-044444-3568.out').read_text().splitlines()[-1])
 p=((1,1,0,0,0),0)
 F=circle(H,p,((1,1,0,2,2),0),(0,1,2,3,4),n)
 return F
def compress(T):
 C=[{a:j for j,a in enumerate(sorted(set(c)))}for c in zip(*T)]
 return {tuple(u[x]for u,x in zip(C,w))for w in T}
def verify(T):
 D=maskaxes({w:w for w in T});c=Counter()
 for w,M in D.items():
  fail=tuple(i for i,N in enumerate(M) if not N)
  assert all(i>1 for i in fail)
  if min(w[:2]):assert not fail
  c[fail]+=1
 print(len(T),[len(set(c))for c in zip(*T)],construct.dimension(T),construct.active_counts(list(T)),c,flush=True)
 assert not any(construct.projections(T,4))
 return c
def partitions(L):
 if len(L)==0:yield [];return
 x=L[0]
 for tmp in partitions(L[1:]):
  yield [[x],*tmp]
  for i,t in enumerate(tmp):
   yield tmp[:i]+[t+[x]]+tmp[i+1:]
def merged(G):return tuple(set.union(*z)for z in zip(*G))
def combine(H):
 P=sorted(ports(H));simple=list(portdata(H,P))
 m=Packed(H)
 d={}
 best=simple
 for part in sorted(partitions(list(range(len(P)))),key=len):
  if len(part)>=len(best):break
  A=[];M=0
  for b in part:
   g=merged([simple[j]for j in b])
   if not all(P[j][0][P[j][1]]not in g[P[j][1]]for j in b):break
   k=tuple(b)
   if k not in d:d[k]=m.aut(g)
   M|=d[k];A.append(g)
  else:
   if m.valid(M):
    print('merged',part,len(A));best=A;break
 return best
if __name__=="__main__":
 F=initial()
 P=list(ports(F));G=list(portdata(F,P))
 print(len(F),P,flush=True)
 verify(compress(expand(F,G)))
 for g in [combine(F)]:
  print(g,flush=True)
  W=compress(expand(F,g));verify(W);Path('first_glue_full.json').write_text(json.dumps(sorted(W)))
