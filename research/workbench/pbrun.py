from penboundcore import *
from multiprocessing import get_context
import sys

def test(z):
 P,k=z
 n=0
 if lower(P)[0]>k:return P,k,0,'skip'
 for p in genred(P,k):
    n+=1
    if r:=works(p,P):return P,k,n,'alive',p,r
 return P,k,n,'dead'
if __name__=='__main__':
 pool=sorted(set(map(canon,part(5))))
 with get_context('fork').Pool(int(sys.argv[1])) as exc:
    for r in exc.imap_unordered(test,[(p,k) for k in range(20,int(sys.argv[2])+1) for p in pool]):print(*r,flush=True)
