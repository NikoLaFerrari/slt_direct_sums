from itertools import product,combinations,permutations
from search_ds import Formula
from rank_budget import bound
from five_bit_search import lex_max
from sat_jobs import run
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import math,sys

def encode(n,k,r,path,anchor2=0):
    form=Formula()
    letters=range(k)
    W=range(1<<n)
    row=[[form.var() for w in W] for i in letters]
    def at_least(v,xs,d):
        for options in combinations(xs,max(0,len(xs)-d+1)):form.add(-v,*options)
    def some(ls):
        if len(ls)==1:return ls[0]
        u=form.var()
        for v in ls:form.add(-v,u)
        form.add(-u,*ls)
        return u
    def tests(b):
        for P in combinations(range(n),b):
            sel=sum(1<<j for j in P)
            yield [tuple(w for w in W if w&sel==a) for a in W if a&~sel==0]
    for i in letters:
        if not anchor2:form.add(*row[i])
        for w in W:
            bit=[row[i][w^(1<<j)] for j in range(n)]
            add=some([row[l][w] for l in letters if l!=i])
            at_least(row[i][w],bit+[add],4)
    union=[some([q[w] for q in row]) for w in W]
    for pat in tests(4):form.add(*(-some([union[w] for w in g]) for g in pat))
    cost=[[] for i in letters]
    for pat in tests(3):
        owners=[]
        for i in letters:
            h=form.var()
            flags=[some([row[i][w] for w in g]) for g in pat]
            form.add(*(-x for x in flags),h)
            for x in flags:form.add(x,-h)
            cost[i].append(h)
            owners.append(h)
        for x,y in combinations(owners,2):form.add(-x,-y)
    if not anchor2:
        for i in letters:form.add(*cost[i])
    # Normalize a degree-three bit vertex of a least-cost slice and a
    # tag neighbor at the origin. Its active directions are 0,1,2.
    if not anchor2:bound(form,cost[0],math.comb(n,3)//k)
    form.add(row[0][0]);form.add(row[1][0])
    for j in range(n):form.add((1 if j<3 else -1)*row[0][1<<j])
    if r>=0:
        for j in range(n):
            if j<r or 3<=j<6-r:form.add(row[1][1<<j])
        if r<3 and r<n:form.add(-row[1][1<<r])
    for i in range(2,k-1):lex_max(form,zip(row[i],row[i+1]),30)
    # Slices with total triple cost one must be full three-faces by Wang.
    # This optional branch does not assume the converse.
    form.write(path)
    return row
def solve(args):
    n,k,r,sec,mode=args
    stem=f'one-{n}-{k}-{r}-{mode}'
    row=encode(n,k,r,stem+'.cnf',mode)
    ret=run(stem,sec,False)
    if ret==10:
        yes={int(x) for l in open(stem+'.log') if l.startswith('v ') for x in l.split()[1:]}
        print('sat',stem,[[j for j,v in enumerate(xs) if v in yes] for xs in row],flush=True)
if __name__=='__main__':
    args=[]
    for k in range(2,9):
        for r in range(4):args.append((6,k,r,150,0))
    with ThreadPoolExecutor(5) as pool:list(pool.map(solve,args))
