from satplane import *
from satmin import job
from satinspect import *
from multiprocessing import get_context
from sat_jobs import solver
import time,os,subprocess
def extra(form,shape,limits,shat,seen,tuples,choices,row):
    m,top=limits
    rr=len(tuples((0,)))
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
    for w,f in first.items():form.add(f if m>>w&1 else -f)
    for i in range(rr):
        ts=[shat((0,),(i,),t) for t in choices[3]]
        bound(form,[-v for v in ts],10-top)
        bound(form,ts,10-(rr-1)*top)
    for j in (1,2):
        if rr==3 and shape[0]=='T':
            for i in range(3):
                ts=[shat((j,),(i,),t) for t in choices[3]]
                bound(form,[-v for v in ts],8)
    # The complete projection on the bits has to have minimum degree 3
    # and is covered by the same VC3 templates for every plane.
    order=list(bits(m))+list(bits(0xffffffff^m))
    a=tuple(range(rr)); t=tuple(range(3))
    if shape[0]!='T':
        for i in range(1,rr-1):
            lex([row[(i,b,c),w] for w in order for b in t for c in t],[row[(i+1,b,c),w] for w in order for b in t for c in t])
    lex([row[(i,0,c),w] for i in a for w in order for c in t],[row[(i,1,c),w] for i in a for w in order for c in t])
    lex([row[(i,b,0),w] for i in a for w in order for b in t],[row[(i,b,1),w] for i in a for w in order for b in t])
    lex([row[(i,b,c),w] for i in a for w in order for b in t for c in t if b!=c],[row[(i,c,b),w] for i in a for w in order for b in t for c in t if b!=c])
if __name__=='__main__':
    shapes=sys.argv[1]
    pool=get_context('fork').Pool(int(sys.argv[2]))
    sec=int(sys.argv[3])
    cases=[]
    for name in shapes.split(','):
        for m in map(int,sys.argv[4:]):
            if tt(m).bit_count()*{'A':3,'B':4,'C':5,'T':3}[name[0]]>10: continue
            cases.append((m,name,sec,tt(m).bit_count()))
    for res in pool.imap_unordered(job,cases):print(*res,flush=True)
    pool.close();pool.join()
