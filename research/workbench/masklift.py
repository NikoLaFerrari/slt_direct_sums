from seedio import *
def instance(fn="nodual1105.jsonl"):
 if fn.endswith(".json"):return {tuple(w) for w in json.load(open(fn))}
 return decode(json.loads(Path(fn).read_text().splitlines()[-1]))
def deficiency(V):
 A=maskaxes({w:w for w in V})
 return {w for w in V if not all(A[w])}
def ms(w,S=None):
 if S is None:return frozenset(enumerate(w))
 return frozenset(zip(S,w))
def initial(V):
 return set(map(ms,deficiency(V)))
def test(V,K=None,details=0):
 n=len(next(iter(V)));a=n-2
 if K is None:K=initial(V)
 A={};B={}
 for T in combinations(range(n),a):
  P={project(w,T)for w in V}
  F={w for w in P if any(ms(w,T)<=g for g in K)}
  C=construct.peel(F)
  if details:print("shared",T,len(C),len(F),len(P))
  if C:A[T]=C
 for T in combinations(range(n),a+1):
  P={project(w,T)for w in V}
  N=maskaxes({w:w for w in P})
  fixed={w:[all((i,w[j])in g or not ms(w,T)-{(i,w[j])}<=g for g in K) for j,i in enumerate(T)]for w in P}
  C=P
  while C:
   U={w for w in C if all(not b or C.intersection(line) for b,line in zip(fixed[w],N[w]))}
   if len(U)==len(C):break
   C=U
  if details:print("quotient",T,len(C),len(P),sum(sum(not v for v in m)for m in fixed.values()))
  if C:B[T]=C
 return A,B
if __name__=="__main__":
 for p in sys.argv[1:] or ["nodual1105.jsonl","rank2-3333-0.json","rank2-4444-4.json","rotor.json"]:
  V=instance(p)
  print("table",p,len(V),construct.active_counts(list(V)),construct.dimension(V),len(initial(V)),construct.dimension(deficiency(V)))
  test(V,details=1)

