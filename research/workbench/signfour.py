from itertools import product,combinations,permutations
from collections import Counter
import sys
sys.path.insert(0,'project/search')
from search_ds import core
Q=list(product(range(2),repeat=4))
qs=[]
def props(mask,l):
 U={w for i,w in enumerate(Q) if mask>>i&1}
 V=set(U)
 for w in Q:
    for j in range(4):
        if j<l or w in U and w[:j]+(1-w[j],)+w[j+1:] not in U:
            V.add(w[:j]+(2,)+w[j+1:])
 return not core(V)
def e(mask):
 return sum(1 for i in range(16) if mask>>i&1 for j in (1,2,4,8) if i&j and mask>>(i^j)&1)
def tab(l):
 seen=set();cases=Counter();examples={}
 shuffles=[]
 for pi in permutations(range(4)):
    if any((i<l)!=(v<l) for i,v in enumerate(pi)):continue
    for comp in range(16):
        shuffles.append([sum(((x>>v)&1)<<i for i,v in enumerate(pi))^comp for x in range(16)])
 for mask in range(1,65536):
    if mask in seen:continue
    ps=[j for j in range(16) if mask>>j&1]
    for p in shuffles:seen.add(sum(1<<p[j] for j in ps))
    if props(mask,l):
        key=mask.bit_count(),e(mask)
        examples[key]=mask;cases[key]+=1
 print('l',l,'max',max(cases),examples[max(cases)],'frontier',[(n,max(v for k,v in cases if k==n)) for n in range(8,max(cases)[0]+1)],flush=True)
if __name__=='__main__':
 for i in range(5):tab(i)
