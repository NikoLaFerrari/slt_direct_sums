from itertools import product,combinations,permutations
from functools import lru_cache
from search_ds import Formula,forbid_pseudocube,projection,core
from strengthen import ternary_prisms
from pure_support import cycles
from rank_budget import bound
from sat_jobs import run
from pathlib import Path
import sys,math
from concurrent.futures import ThreadPoolExecutor
def gen(shape,path,U=0xffffffff,cap=10,require=False,root=True,low=None,rec=False):
    sizes=tuple({'A':3,'B':4,'C':5,'D':6,'T':3,'Q':4,'P':3,'E':7,'F':8,'G':9}[c] for c in shape)
    n=len(sizes)
    assert n in (2,3)
    form=Formula()
    letters=list(product(*(range(k) for k in sizes)))
    words=[j for j in range(32) if U>>j&1]
    row={(h,w):form.var() for h in letters for w in words}
    axes=tuple(range(n))
    choices={k:tuple(combinations(range(5),k)) for k in range(1,5)}
    @lru_cache(None)
    def tuples(ids):return list(product(*(range(sizes[i]) for i in ids)))
    def orvar(ls):
        if len(ls)==1:return ls[0]
        v=form.var()
        for x in ls:form.add(-x,v)
        form.add(-v,*ls)
        return v
    def andvar(ls):
        if len(ls)==1:return ls[0]
        v=form.var()
        form.add(*(-x for x in ls),v)
        for x in ls:form.add(x,-v)
        return v
    @lru_cache(None)
    def seen(ids=(),labs=()):
        ls=[h for h in letters if projection(h,ids)==labs]
        return {w:orvar([row[h,w] for h in ls]) for w in words}
    @lru_cache(None)
    def shat(ids,labs,j):
        mask=sum(1<<l for l in j)
        g=seen(ids,labs)
        return andvar([orvar([v for w,v in g.items() if w&mask==k]) for k in range(32) if k&~mask==0])
    def implies_at_least(x,items,t):
        if t<=0:return
        for z in combinations(items,max(0,len(items)-t+1)):form.add(-x,*z)
    for h in letters:
        for w in words:
            v=row[h,w]
            bits=[row[h,w^(1<<j)] for j in range(5) if (h,w^(1<<j)) in row]
            implies_at_least(v,bits,2)
            tag=[]
            for j in axes:
                opts=[row[(h[:j]+(a,)+h[j+1:],w)] for a in range(sizes[j]) if a!=h[j]]
                r=orvar(opts)
                if shape[j] in 'PQ' or (shape[j]=='T' and h[j]<2):form.add(-v,r)
                tag.append(r)
            implies_at_least(v,tag+bits,n+2)
    for j in axes:
        for x in range(sizes[j]):
            vs=list(seen((j,),(x,)).values())
            if n==3:form.add(*vs)
            if n==3 and cap<10 and j==0 and x==0:bound(form,[shat((j,),(x,),t) for t in choices[3]],cap)
        for t in choices[3]:
            q=[shat((j,),(x,),t) for x in range(sizes[j])]
            for v,w in combinations(q,2):form.add(-v,-w)
            if root and t==choices[3][0] and shape[j] not in 'T' and (not j==0 or cap==10 or n==2):
                for v in q[1:]:form.add(-v)
    for j,k in combinations(axes,2):
        ps=(j,k);boxes=cycles([sizes[j],sizes[k]]) if max(sizes[j],sizes[k])<=5 else []
        for t in choices[2]:
            q={lab:shat(ps,lab,t) for lab in tuples(ps)}
            if boxes:
                for box in boxes:form.add(*(-q[lab] for lab in box))
            else:forbid_pseudocube(form,q,False)
            if n==3:
                for lab,x in q.items():form.add(-x,shat((j,),(lab[0],),t));form.add(-x,shat((k,),(lab[1],),t))
    if n==3:
        for t in choices[1]:
            q={h:shat(axes,h,t) for h in letters}
            if sizes==(3,3,3):
                for pat in ternary_prisms(sizes):
                    form.add(*(-q[h] for h in pat))
            else:forbid_pseudocube(form,q,False)
        for t in choices[2]:
            q=[shat(axes,h,t) for h in letters]
            bound(form,q,sum(sizes)-2)
            for h,v in zip(letters,q):
                for ids in combinations(axes,2):
                    form.add(-v,shat(ids,projection(h,ids),t))
    for t in choices[4]:form.add(-shat((),(),t))
    if n==2:bound(form,[shat((),(),t) for t in choices[3]],cap)
    if rec:
        if rec=="weight":from satloww import extra
        elif n==3:from satfull5 import extra
        else:from satmin import extra
        extra(form,shape,low,shat,seen,tuples,choices,row)
    elif n==2 and isinstance(low,str):
        pv=[]
        for j in axes:
            tags=(j,)
            z=[[shat(tags,lab,t) for lab in tuples(tags)] for t in choices[2]]
            for lab in tuples(tags):
                form.add(*seen(tags,lab).values())
            if j==0:
                # A pair owned by just the first row.
                form.add(z[0][0])
                for v in z[0][1:]:form.add(-v)
                if low[0] in 'LU':
                    # Translate a realized word at b0 to zero.
                    form.add(row[(0,0),0])
                if low[0]=='A':
                    form.add(shat(axes,(0,0),(0,1)))
                    form.add(row[(0,0),0])
            if low[0] in 'UD':
                # db + 2*(10-j_b) <=19
                block=[v for ls in z for v in ls]+[-orvar(ls) for ls in z for _ in range(2)]
                pv+=block
                if j==0:bound(form,block,19)
                if low[0]=='D' and j==1:
                    tv=[shat((),(),t) for t in choices[3]]
                    bound(form,pv+tv+tv,39)
            if low=='LEAF' and j==1:
                form.add(z[0][0])
                for v in z[0][1:]:form.add(-v)
        if low.startswith('L') and low.endswith('1'):
            for t in choices[3]:
                if 0 in t and 1 in t:form.add(-shat((),(),t))
    elif n==2 and isinstance(low,tuple):
        # B row projected cost
        ids=(0,)
        bound(form,[shat(ids,lab,t) for t in choices[2] for lab in tuples(ids)],low[0])
        if len(low)>1:
            ids=(1,)
            bound(form,[shat(ids,lab,t) for t in choices[2] for lab in tuples(ids)],low[1])
    elif low is not None:
        p={}
        for h in letters:
            for t in choices[2]:p[h,t]=shat(axes,h,t)
        bound(form,list(p.values()),low)
    if require:
        for w in words:form.add(seen((),())[w])
    if n==3:
        g=seen((),())
        for w in words:
            implies_at_least(g[w],[g[w^(1<<j)] for j in range(5) if w^(1<<j) in g],3)
    if root and U==0xffffffff:
        # Some bit pattern occurs, translate it to 0.
        form.add(seen((),())[0])
        if n==2:
            axes2=tuple(j for j in axes if shape[j]!='T')
            if axes2:form.add(seen(axes2,(0,)*len(axes2))[0]) if not any(shape[j]!='T' for j in axes) else None
    else:form.add(*row.values())
    form.write(path)
    return form.variables,form.clauses,row
def solve(item):
    key,shape,U,cap,require,root,low,sec=item
    stem='f5-'+key
    a,b,vs=gen(shape,stem+'.cnf',U,cap,require,root,low)
    print(stem,a,b,flush=True)
    s=run(stem,sec,False)
    if s==10:
        yes={int(x) for l in open(stem+'.log') if l.startswith('v ') for x in l.split()[1:]}
        print('SAT',stem,{h:[w for (k,w),i in vs.items() if k==h and i in yes] for h in sorted(set(h for (h,w) in vs))},flush=True)
if __name__=='__main__':
    args=[]
    if sys.argv[1]=='pre':
        for shape in ['AA','BB','CC','DD','TT','TTT','AAA']:
            if len(shape)==2:
                for u in [38761303,0xffffffff]:
                    args.append((f'{shape}-{u}',shape,u,3,False,True,None,240))
            else:
                for j,u in enumerate(map(int,open('cores5.txt'))):args.append((f'{shape}-{j}',shape,u,10,False,True,None,90))
    with ThreadPoolExecutor(7) as pool:list(pool.map(solve,args))
