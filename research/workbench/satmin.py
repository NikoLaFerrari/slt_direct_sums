from satplane import *
from multiprocessing import get_context
from sat_jobs import solver
import time,os,subprocess
from ubits import bits,profile,neighbors

def make(m,shape,path,top=16):
    z=(m,top)
    return gen(shape,path,0xffffffff,10,False,False,z,True)
def extra(form,shape,limits,shat,seen,tuples,choices,row):
    m,top=limits
    rr=len(tuples((0,)))
    cc=len(tuples((1,)))
    first=seen((0,),(0,))
    def lex(x,y):
        q=None
        for a,b in zip(x,y):
            tail=[] if q is None else [-q]
            form.add(*tail,a,-b)
            nq=form.var()
            form.add(*tail,-a,-b,nq)
            form.add(*tail,a,b,nq)
            q=nq
    if m is not None:
        for w,f in first.items():form.add(f if m>>w&1 else -f)
    ps=[[shat((0,),(i,),t) for t in choices[2]] for i in range(rr)]
    d=profile(m).bit_count() if m else 0
    if top is not None:
        bound(form,sum(ps[1:] if m is not None else ps,[]),top-d)
        for s in ps[1:]:
            bound(form,[-v for v in s],10-d)
            bound(form,s,min(10,top-(rr-1)*d))
        if m is not None and d>0:
            allj=[t for t in choices[2] if shat((0,),(0,),t)]
    # Sorting the labels of each unrestricted tag.
    order=list(bits(m))+list(bits(0xffffffff^m)) if m else list(range(32))
    if shape[0] in 'ABC':
        for i in range(1 if m is not None else 0,rr-1):
            lex([row[(i,c),w] for w in order for c in range(cc)],[row[(i+1,c),w] for w in order for c in range(cc)])
    if shape[1] in 'ABC':
        for c in range(cc-1):
            lex([row[(i,c),w] for i in range(rr) for w in order],[row[(i,c+1),w] for i in range(rr) for w in order])
def job(z):
    m,shape,limit,top=z
    path='slt-min-'+shape+'-'+str(m)+'-'+str(os.getpid())
    a,b,vs=make(m,shape,path+'.cnf',top)
    start=time.monotonic()
    pr=subprocess.run([solver,'-t',str(limit),path+'.cnf'],capture_output=True,text=True)
    sec=round(time.monotonic()-start,2)
    if pr.returncode==10:
        ans={int(x) for l in pr.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
        S=[sum(1<<w for (k,w),i in vs.items() if k==h and i in ans) for h in sorted(set(h for (h,w) in vs))]
    else:S=[]
    return shape,m,pr.returncode,sec,a,b,' '.join(map(str,S))
if __name__=='__main__':
    shapes=sys.argv[1]
    pool=get_context('fork').Pool(int(sys.argv[2]))
    sec=int(sys.argv[3])
    cases=[]
    if int(sys.argv[4])==0:cases.append((0,shapes,sec,int(sys.argv[6])))
    for ln in open('loworbits.txt'):
        j,u,n,t=map(int,ln.split())
        if int(sys.argv[4])<=j<=int(sys.argv[5]):cases.append((u,shapes,sec,int(sys.argv[6])))
    for res in pool.imap_unordered(job,cases):print(*res,flush=True)
    pool.close();pool.join()
