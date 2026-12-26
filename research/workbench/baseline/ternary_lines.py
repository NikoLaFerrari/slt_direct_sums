"""Audit the residual T-line rule for the TTTB and TTTT marginal shapes."""
from collections import Counter
from itertools import product
from box_parity import SPACES


def classify():
    spaces = {0:(0,), **SPACES}
    counts = Counter()
    ordinary = 0
    for a,b,c in product(spaces,repeat=3):
        if not (a|b) or (a^b)&~c:
            continue
        if any((x or y) and ((x^y)&~c)==0 for x,y in product(spaces[a],spaces[b])):
            ordinary += 1
            continue
        cost = sum(len(spaces[m]).bit_length()-1 for m in (a,b,c))
        signature = (a.bit_count(), b.bit_count(), c.bit_count(), (a|b|c).bit_count(), cost)
        counts[signature] += 1
    assert counts == {(6,7,6,9,4):36, (7,6,6,9,4):36}
    return ordinary,counts

if __name__=="__main__":
    n,exceptions=classify()
    print("Line triples with an even certificate:",n)
    print("Exceptions by layer sizes, union size and cycle cost:",dict(exceptions))
