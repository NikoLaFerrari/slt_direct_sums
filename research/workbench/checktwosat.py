from itertools import product, permutations, combinations
import sys
sys.path.insert(0,'project/search')
from search_ds import Formula,forbid_pseudocube,projection
from five_bit_search import lex_max
from rank_budget import bound
from pure_support import cycles
F=Formula()
def ran(j):return range([3,3,4,4][j])
pos=tuple(product(range(2),repeat=2))
occ={w:F.var() for w in product(*(ran(j) for j in range(4))) if w[:2]!=(2,2)}
def move(w,i,v):return w[:i]+(v,)+w[i+1:]
for p in pos:
 F.add(*(x for w,x in occ.items() if w[:2]==p))
for w,x in occ.items():
 if 2 not in w[:2]:
  for i in range(4):
   F.add(-x,*(occ[move(w,i,y)] for y in ran(i) if w[i]!=y))
# Each observed projection must be peelable.
for axes in combinations(range(4),3):
 obs={}
 for w,u in occ.items():
  g=projection(w,axes)
  if g not in obs:obs[g]=F.var()
  F.add(-u,obs[g])
 forbid_pseudocube(F,obs,False)
 bound(F,list(obs.values()),30 if 0 not in axes or 1 not in axes else 24)
# no cancellation between cycles in two graphs
for c in cycles((4,4)):
 for p,q in combinations(pos,2):
  F.add(*(-occ[s+tuple(e)] for s in (p,q) for e in c))
ints={w:v for w,v in occ.items() if 2 not in w[:2]}
# symmetry
p4=list(permutations(range(4)))
for p,q in product(p4,repeat=2):
 if sum(i!=v for i,v in enumerate(p))+sum(i!=v for i,v in enumerate(q))>5:continue
 lex_max(F,((x,ints[i,j,p[a],q[b]]) for (i,j,a,b),x in ints.items()),20)
for h,g,s,t in product(range(2),repeat=4):
 def act(i,j,a,b):
  i^=h;j^=g
  return (j if s else i,i if s else j,b if t else a,a if t else b)
 lex_max(F,((x,ints[act(*w)]) for w,x in ints.items()))
print(F.variables,F.clauses)
F.write('twosat.cnf')
