from satplane import *
from multiprocessing import get_context
from sat_jobs import solver
import time,os,subprocess
from five_bit_search import lex_max

def extra(form,shape,limits,shat,seen,tuples,choices,row):
    q,xx,cap=limits
    rr=len(tuples((0,)))
    cc=len(tuples((1,)))
    assert cc==len(xx)
    for c,u in enumerate(xx):
        for v in range(32):
            a=row[(0,c),v]
            form.add(a if u>>v&1 else -a)
    # First row cost q fixed. Every other occupied row/column costs at least q.
    groups={(b,c):[shat((0,1),(b,c),p) for p in choices[2]] for b in range(rr) for c in range(cc)}
    for j in range(2):
        for a in range(rr if not j else cc):
            if a==0 and not j:continue
            g=[v for h,xs in groups.items() if h[j]==a for v in xs]
            form.add(*g)
            bound(form,[-v for v in g],len(g)-q)
            bound(form,g,cap-(rr-1)*q)
    later=[v for h,xs in groups.items() if h[0]!=0 for v in xs]
    bound(form,later,cap-q)
    for i in range(1,rr-1):
        lex_max(form,((row[(i,c),w],row[(i+1,c),w]) for c in range(cc) for w in range(32)),30)
    for c in range(cc-1):
        if xx[c]!=xx[c+1]:continue
        lex_max(form,((row[(b,c),w],row[(b,c+1),w]) for b in range(1,rr) for w in range(32)),30)
def one(z):
    key,q,xx,cap,sec=z
    stem='wt-'+str(os.getpid())
    f=stem+'.cnf'
    a,b,vs=gen('AA',f,0xffffffff,10,False,False,(q,xx,cap),'weight')
    t=time.monotonic()
    pr=subprocess.run([solver,'-t',str(sec),f],capture_output=True,text=True)
    secs=round(time.monotonic()-t,2)
    if pr.returncode==10:
        yes={int(x) for l in pr.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
        data=[sum(1<<w for (k,w),i in vs.items() if k==h and i in yes) for h in sorted(set(h for h,w in vs))]
    else:data=[]
    return key,q,xx,pr.returncode,secs,data
if __name__=='__main__':
    args=[]
    for j,l in enumerate(open('smallstars.log')):
        q,x,y,z,p,t=map(int,l.split())
        if j<13 or j%113==0:
            args.append((j,q,[x,y,z],23,100))
    with get_context('fork').Pool(3) as pool:
        for x in pool.imap_unordered(one,args):print(*x,flush=True)
