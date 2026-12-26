from pathlib import Path
from collections import Counter
def bits(t):return (t|t>>8|t>>16)&255
def mind(x):return min(sum((x>>(i^j))&1 for j in (1,2,4)) for i in range(8)if x>>i&1)
for a in ['ord3.txt','go3.pending','go33.pending','go34.pending','go44.pending']:
 print(a,Counter((mind(bits(int(l.split()[0]))),bits(int(l.split()[0])).bit_count()) for l in open(a)))
