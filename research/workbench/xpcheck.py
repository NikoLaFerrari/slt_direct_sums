from pentagon import *
from itertools import product
import sys
sys.path.insert(0,'project')
from check_ds_witnesses import ds_dimension
items=[(0,0,0)]+sorted(S,key=lambda t:(t[2].bit_count(),t[0]))
grid=[list(map(int,l.split())) for l in list(open('pc40.log'))[1:]]
record=[(i,j,*[w>>k&1 for k in range(5)]) for i,ls in enumerate(grid) for j,t in enumerate(ls) for w in bits(items[t][0])]
A=onion([items[t][0] for ls in grid for t in ls]);print('total',len(record),A,score({(i,j):items[t][0] for i,ls in enumerate(grid) for j,t in enumerate(ls) if t}))
print('activity',Counter(sum(any(v!=a and v[:i]+v[i+1:]==a[:i]+a[i+1:] for a in record) for i in range(7)) for v in record))
print('DS',ds_dimension(record));print([[items[t][0] for t in ls] for ls in grid])
for m in X:print(list(bits(m)))
