import sys
sys.path[:0]=['project','project/search']
from check_ds_witnesses import ds_dimension
from lpplane import sh
from itertools import product,combinations
from collections import Counter
from pathlib import Path

def load(name):
 b=int(name[4]);q=3**3
 pos={int(k)-1 for l in open(name) if l.startswith('v') for k in l.split()[1:] if int(k)>0}
 return {(*[(x//3**i)%3 for i in [2,1,0]],*[(x//q)>>i&1 for i in range(b)]) for x in pos if x<q*2**b}
def proj(A,J):return {tuple(h[i] for i in J) for h in A}
def s(A,J):return int(len(proj(A,J))==2**len(J))
def slic(A,x,y):return {h for h in A if h[x]==y}
def red(A,J):return [set(h for h in A if tuple(h[i] for i in J)==v) for v in proj(A,J)]
def total(A,G,k):return sum(s(A,J) for J in combinations(G,k))
def d(A,a,G,k):return total(A,G,k)+sum(max(0,sum(s(B,J) for B in red(A,(a,)))-1) for J in combinations(G,k-1))
def stats(A):
 b=range(3,len(next(iter(A))));tags=range(3);g=proj(A,b)
 print('N',len(A),'DS',ds_dimension(A),'tags',list(len(proj(A,[a])) for a in tags),'m',sum(1<<sum(v<<j for j,v in enumerate(w)) for w in g))
 print('V',[(i,sum(total(V,b,2) for J in combinations(tags,i) for V in red(A,J))) for i in range(4)],'t',total(A,b,3))
 for a in tags:
    j=d(A,a,b,2);t=d(A,a,b,3);W=sum(d(V,a,b,2) for V in red(A,[k for k in tags if k!=a]))
    print('a',a,'j',j,'t',t,'w',W,'z',W-3*j+1.75*t,'val',W-3*j+3.25*t)
if __name__=='__main__':
 for name in sys.argv[1:]:
    print(name)
    a=load(name)
    if a:stats(a)
