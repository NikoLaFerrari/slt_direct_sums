from maskfind import *
import functools
from itertools import permutations
def invols(C):
 if not C:
  yield {}
  return
 a,*L=C
 for g in invols(L):
  yield g
  yield {a:a,**g}
 for x in L:
  for g in invols([b for b in L if b!=x]):
   yield {a:x,x:a,**g}
def align(C,ordinary=False):
 D=sorted(C-{0})if ordinary else sorted(C)
 return [{**g,**({0:0}if ordinary else {})}for g in invols(D)]
def states(H):
 return [align(c,i<2)for i,c in enumerate(map(set,zip(*H)))]
def maps(H,must):
 C=states(H)
 for j,(w,i) in enumerate(must):
  for k,x in enumerate(w):
   if k!=i:C[k]=[d for d in C[k]if x in d]
 T=[defaultdict(set)for j in range(5)]
 for w in H:
  for i,t in enumerate(T):t[w[:i]+w[i+1:]].add(w[i])
 def hit(w,i,M):
  q=tuple(M[j].get(x,-1) for j,x in enumerate(w) if j!=i)
  z=T[i].get(q)
  return z and (len(z)>1 or M[i].get(w[i],-1) not in z)
 for M in product(*C):
  if all(hit(w,i,M) for w,i in must):
   yield M,hit
def overlay(H,M):
 C=list(map(set,zip(*H)));B=[max(s)+1 for s in C]
 return H|{tuple(m.get(x,x+b) for m,x,b in zip(M,w,B))for w in H}
def search(H,mode=3,name='pair',fuel=5500,verbose=True):
 L=list(ports(H,mode))
 Z=Counter();s=time.monotonic()
 m=Packed(H)
 K=[]
 for w,i in L:
  if i<2 and w[i]==0:K.append((w,i));continue
  if i<2 or i==4:
   G=next(portdata(H,[(w,i)]))
   if not m.valid(m.aut(G)):K.append((w,i))
 if not K:K=[min(L,key=lambda t:t[1])]
 if verbose:print(name,len(H),len(L),len(K),K,flush=True)
 lines=defaultdict(list)
 best=99
 for M,hit in maps(H,K):
  Z['mapped']+=1
  P=[(w,i) for w,i in L if not hit(w,i,M)]
  if len(P)>best+1:continue
  F=overlay(H,M)
  if F==H:continue
  if any(t for a,t in sizes(F).values()):continue
  Z['dim']+=1
  P=sorted(ports(F,mode));G=list(portdata(F,P));d=Packed(F)
  bad0=0;bad=0;all_auto=0
  for (w,i),g in zip(P,G):
   if i<2 and not w[i]:bad+=1;bad0+=1;continue
   A=d.aut(g)
   if d.valid(all_auto|A):all_auto|=A
   else:
    bad+=1
    if not d.valid(A):bad0+=1
  if bad<best:
   best=bad
   if verbose:print(name,'best',Z,len(F),len(P),bad0,bad,M,flush=True)
   Path('co-'+name+'.json').write_text(json.dumps(sorted(F)))
   if not bad:return F
  if Z['mapped']>=fuel or Z['dim']>=100:break
 if verbose:print(name,Z,best,round(time.monotonic()-s,3),flush=True)
def main():
 for f in sys.argv[2:]:
  H=decode(Path(f).read_text().splitlines()[-1])
  search(H,int(sys.argv[1]),f.replace(".out",""))
if __name__=="__main__":main()
