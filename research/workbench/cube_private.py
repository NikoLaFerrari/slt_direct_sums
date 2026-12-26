from itertools import combinations
from collections import defaultdict, Counter
from pathlib import Path
import sys
sys.path.insert(0,'project/search')
from search_ds import Formula
from sat_jobs import run
def sub(m):
    t=m
    while True:
        yield t
        if not t:return
        t=(t-1)&m
def faceid(n,k):
    return [sum(1<<j for j in c)for c in combinations(range(n),k)]
def create(n,b,dim,stem):
    f=Formula();allm=(1<<n)-1
    vertices=list(range(1<<n))
    on={w:f.var()for w in vertices}
    active={m:f.var()for m in faceid(n,b)}
    faces={(m,w):f.var()for m in active for w in sub(m^allm)}
    fixed=(1<<(b-1))-1
    low={w:f.var()for w in sub(fixed^allm)}
    pick=((1<<dim)-1)|(((1<<(b-dim))-1)<<(b-1))
    f.add(faces[pick,0])
    for m in active:
        allvals=[]
        if (m&fixed).bit_count()<dim:f.add(-active[m])
        for w in sub(m^allm):
            v=faces[m,w]
            allvals.append(v)
            f.add(-v,active[m])
            for r in sub(m):f.add(-v,on[w|r])
        f.add(-active[m],*allvals)
        for v1,v2 in combinations(allvals,2):f.add(-v1,-v2)
    for w in vertices:
        current=[faces[m,w&~m]for m in active]
        p=low[w&~fixed]
        f.add(-p,on[w])
        f.add(-on[w],*current)
        for v in current:
            f.add(-v,p,*(z for z in current if z!=v))
    for m in faceid(n,b+1):
        choices=[]
        for z in sub(m):
            c=f.var()
            choices.append(c)
            for w in sub(m^allm):f.add(-c,-on[z|w])
        f.add(*choices)
    for m in active:
        choices=[]
        for z in sub(m&~fixed):
            v=f.var()
            choices.append(v)
            for t in sub(allm&~(m|fixed)):f.add(-v,-low[z|t])
        f.add(-active[m],*choices)
    f.write(stem+'.cnf')
    return on,faces,low
def task(n,b,j,t=10):
    stem=f'cp-{n}-{b}-{j}'
    w,f,l=create(n,b,j,stem)
    st=run(stem,t,False)
    if st==10:
        val={int(x)for line in open(stem+'.log')if line.startswith('v ')for x in line.split()[1:]if int(x)>0}
        print({a:b for(a,b),i in f.items()if i in val},[(a,b)for(a,b),i in f.items()if i in val])
        print(len([k for k,i in w.items()if i in val]),[k for k,i in l.items()if i in val])
if __name__=='__main__':
    for j in [2,1,0]:task(7,3,j,12)

