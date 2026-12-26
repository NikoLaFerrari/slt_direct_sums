from star_aa import *
from satinspect import tt
from five_bit_search import encode
from rank_budget import bound
from pathlib import Path
import json
from itertools import product

def transform(P,p):return sum(1<<p[j] for j in bits(P))
def hv(form,rows,union,shattered,forbid):
 hvars=[]
 for pair in GROUPS[2]:
    g=[shattered((0,1),h,pair) for h in product(range(3),repeat=2)]
    v=form.var();hvars.append(v)
    bound(form,g+[-v]*6,9)
 for P in forbid:form.add(*(-hvars[i] for i in bits(P)))

def find(m,sec,wlimit,limit=60):
 path=Path(f'hv_{m}_{os.getpid()}.cnf')
 js=[GROUPS[2][j] for j in bits(profile(m))]
 TS=set(); raw=[]
 start=time.monotonic()
 while True:
    def rule(*args):hv(*args,sorted(TS))
    if len(TS)>=limit:return m,tt(m).bit_count(),-1,round(time.monotonic()-start,2),sorted(TS),raw
    a,b=encode(0,m,path,'AA',True,True,constraints=[(js,wlimit)] if wlimit else [],extra=rule)
    pr=subprocess.run([solver,'-t',str(sec),str(path)],capture_output=True,text=True)
    if pr.returncode!=10:return m,tt(m).bit_count(),pr.returncode,round(time.monotonic()-start,2),sorted(TS),raw
    model={int(x) for l in pr.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
    idx=1;qs=[]
    for h in product(range(3),repeat=2):
        s=0
        for w in bits(m):
            if idx in model:s|=1<<w
            idx+=1
        qs.append(profile(s))
    vals=[sum(q>>j&1 for q in qs) for j in range(10)]
    P=sum(1<<j for j in range(10) if vals[j]>=4)
    raw.append([P,vals]);
    assert all(t&~P for t in TS)
    candidates=TS|{transform(P,p) for p in induced(m)}
    TS={t for t in candidates if not any(j!=t and not j&~t for j in candidates)}

def runx(t):return find(*t)
if __name__=='__main__':
 args=[]
 for m in set(m for m,i in testlist()):
    args.append((m,int(sys.argv[2]),int(sys.argv[3])))
 args.sort(key=lambda t:(t[0] in (16383,16381,1013631),tt(t[0]).bit_count(),t[0]))
 with get_context('fork').Pool(int(sys.argv[1])) as pool:
    for x in pool.imap_unordered(runx,args):print(json.dumps(x),flush=True)
