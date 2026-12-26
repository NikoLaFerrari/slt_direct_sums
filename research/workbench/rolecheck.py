from glue import *
def check(V,L,form=0):
 costs=[]
 for k in range(3):
  S=[p for p in range(3) if p!=k]; keep=(0,1,S[0]+2,S[1]+2)
  R={project(w,keep) for w in V}
  def external(i,w):
   if i>1:return False
   def matches(r):
    if r[1-i]!=w[1-i] and not (form&8):return False
    return all(r[s+2]==x or (form&1 and x==0) for x,s in zip(w[2:],S))
   if any(matches(r) for r in L[i,k]):return True
   if form&2:
    # second possible letter at same slot
    if any(sum(matches(r) for r in L[i,j])>=2 for j in S):return True
    if all(any(matches(r) for r in L[i,j])for j in S):return True
   return False
  T=set(R)
  while T:
   n=len(T)
   for i in range(4):
    c=Counter(w[:i]+w[i+1:] for w in T)
    T={w for w in T if external(i,w) or c[w[:i]+w[i+1:]]>=2}
   if len(T)==n:break
  costs.append(len(T))
 return costs
if __name__=="__main__":
 for p in sys.argv[1:]:
  V=decode(json.loads(Path(p).read_text().splitlines()[-1]))
  L=requirements(V)
  for form in [0,1,3,11]:
   print(p,form,check(V,L,form),check(V,{k:{r for r in s if r[2:].count(0)==1}for k,s in L.items()},form))
