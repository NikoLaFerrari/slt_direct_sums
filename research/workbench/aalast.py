from special5 import encode,GROUPS,lex_max
from satinspect import *
from rank_budget import bound
from sat_jobs import solver
from pathlib import Path
from multiprocessing import get_context
import time,os,subprocess,sys
def maps():
 for p in permutations(range(5)):
    perm=[sum(1<<p[j] for j in bits(x)) for x in range(32)]
    for i in range(32):yield tuple(x^i for x in perm)
def image(m,f):return sum(1<<f[w] for w in bits(m))
def isvalid(u):
 return all(len({x&(31^1<<i) for x in bits(u)})<16 for i in range(5))
def orbit(m):return sorted({image(m,f) for f in maps()})
def groups(x,ys):
 stabilizer=[f for f in maps() if image(x,f)==x]
 return sorted({min(image(y,f) for f in stabilizer) for y in ys})
def selector(form,unions,items):
    dis=[]
    for group in items:
        v=form.var()
        dis.append(v)
        for mask,cells in zip(group,unions):
            for w,x in cells.items():
                form.add(-v,x if mask>>w&1 else -x)
    form.add(*dis)
    return dis
def restrict(form,rows,union,shattered,info):
    code,m,first=info
    L=list(product(range(3),repeat=3))
    def comp(move):lex_max(form,((rows[h,w],rows[move(h),w]) for w in range(32) for h in L),80)
    if code.startswith('three'):
        p=[(y,z) for x,y,z in (map(int,l.split()) for l in open('famlast.txt')) if x==m]
        ys=sorted(set(y for y,z in p))
        yh=groups(m,ys)
        if first>=0:yh=yh[first::int(code[5:])]
        pairs=[(y,z) for y,z in p if y in yh]
        selector(form,[union((0,),(1,)),union((0,),(2,))],pairs)
        for j in [1,2]:
            for i in [0,1]:
                comp(lambda h:h[:j]+(2*i+1-h[j] if i<=h[j]<=i+1 else h[j],)+h[j+1:])
        comp(lambda h:(h[0],h[2],h[1]))
    else:
        us=[u for u in orbit(996159) if isvalid(u|m)]
        yset=groups(m,us)
        if first>=0:yset=yset[first::int(code[3:])]
        for j in [0,1,2]:
            ms=[m] if j==0 else (yset if j==1 else us)
            v=selector(form,[union((j,),(0,))],[(z,) for z in ms])
            for lab in (1,2):
                ts=[shattered((j,),(lab,),p) for p in GROUPS[3]]
                bound(form,[-x for x in ts],7)
            for pair in GROUPS[2]:
                gammas=[]
                for b in range(3):
                    g=[shattered((0,1,2),h,pair) for h in L if h[j]==b]
                    gamma=form.var()
                    if b==0: bound(form,[-x for x in g]+[gamma]*4,9)
                    else: bound(form,g+[gamma]*7,9)
                    gammas.append(gamma)
                for z,sel in zip(ms,v):
                    center=next(i for i in range(5) if all((w^(1<<i)) in bits(z) for w in bits(z)))
                    if center in pair:
                        for gamma in gammas:form.add(-sel,gamma)
            comp(lambda h:h[:j]+((3-h[j]) if h[j] else 0,)+h[j+1:])
def solve(arg):
    code,m,i,sec=arg
    path=f'aaa-{code}-{m}-{i}.cnf'
    a,b=encode(3,m,path,'AA',False,False,tt(m).bit_count(),False,special=(code,m,i))
    t=time.monotonic()
    p=subprocess.run([solver,'-t',str(sec),path],capture_output=True,text=True)
    return code,m,i,p.returncode,round(time.monotonic()-t,2),a,b
if __name__=='__main__':
    args=[]
    n=int(sys.argv[1])
    for i in range(n):
        for kind,m in [('two',996159),('three',1013631)]:
            args.append((kind+str(n),m,i,int(sys.argv[3])))
    with get_context('fork').Pool(int(sys.argv[2])) as pool:
        for x in pool.imap_unordered(solve,args):print(*x,flush=True)
