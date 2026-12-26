from compressbits import *
import two_tag_construction as tc
def family(F,G):
 J=[sum(1<<j for j,D in enumerate(G) if a not in D[k])for k,c in enumerate(zip(*F)) for a in c]
def labels(H,D,V):
 U=sorted(subs(V));s=len(H)
 C=[{a:{t:min(t^v for v in D[k,a])for t in U}for a in c}for k,c in enumerate(zip(*H))]
 return {w:[tuple((a,C[k][a][t])for k,a in enumerate(w))for t in U]for w in H}
def minimum(T):
 S=maskaxes({w:w for w in T})
 def peels(w):
  L=set(T);L.remove(w)
  nxt={u for G in S[w]for u in G if u in L}
  while nxt:
   step={v for v in nxt if sum(any(u in L for u in G)for G in S[v])<4}
   L-=step
   nxt={u for v in step for G in S[v]for u in G if u in L}
  return not L
 return peels
def test(H):
 P=sorted(ports(H));V=[1,1,2,4,7,7];B=list(portdata(H,P));D=bitmaps(H,P,V,B)
 F=labels(H,D,V);T={v for L in F.values()for v in L}
 K=tc.minimum_moves(T,4)
 check=minimum(K)
 print(len(T),len(K))
 W={v for w,L in F.items() if L[0] in K and check(L[0]) for v in L}
 print(len(W),construct.dimension(W))
 for S,C in construct.projections(W,3):print(S,len(C),flush=True)
if __name__=="__main__":test(initial())
