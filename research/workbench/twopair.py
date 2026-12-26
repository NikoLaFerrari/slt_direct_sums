from functools import lru_cache,reduce
from itertools import product,combinations
from collections import Counter
import operator
def valid(u):
    return not any((u&mask).bit_count()==1 for mask in [7,56,448,73,146,292])
graphs=[g for g in range(512)if valid(g)]
cycles0=[g for g in graphs if all((g&mask).bit_count()%2==0 for mask in [7,56,448,73,146,292])]
cycs=[[g for g in cycles0 if not g&~h]for h in range(512)]
dim=[len(s).bit_length()-1 for s in cycs]
def cap(a,b):
    return sum(not ((x^y)&a&b) for x in cycs[a]for y in cycs[b]).bit_length()-1
if __name__=='__main__':
    hist=Counter()
    for a,b in product(graphs,repeat=2):
        c=cap(a,b)
        if c==0 and a|b:
            hist[(a.bit_count(),b.bit_count(),(a&b).bit_count(),(a|b).bit_count(),dim[a|b])]+=1
    print(len(graphs),Counter(dim[g]for g in graphs),hist)

