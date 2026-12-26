from star_aa import *
from satinspect import tt
from five_bit_search import encode
from rank_budget import bound
from pathlib import Path
import json
from itertools import product

def need(form,rows,union,shattered,forbid):
 threshold,cap=forbid
 signals=[]
 for pair in GROUPS[2]:
    g=[shattered((0,1),h,pair) for h in product(range(3),repeat=2)]
    v=form.var();signals.append(v)
    bound(form,g+[-v]*(10-threshold),9)
 bound(form,signals,cap)

def find(arg):
 m,sec,k,arg=arg
 path=Path(f'seps_{m}_{os.getpid()}.cnf')
 def rule(*args):need(*args,(k,arg))
 a,b=encode(0,m,path,'AA',True,True,extra=rule)
 start=time.monotonic()
 pr=subprocess.run([solver,'-t',str(sec),str(path)],capture_output=True,text=True)
 vals=[]
 if pr.returncode==10:
    model={int(x) for l in pr.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
    idx=1;qs=[]
    for h in product(range(3),repeat=2):
        s=0
        for w in bits(m):
            if idx in model:s|=1<<w
            idx+=1
        qs.append(profile(s))
    vals=[sum(q>>j&1 for q in qs) for j in range(10)]
 return tt(m).bit_count(),m,k,arg,pr.returncode,round(time.monotonic()-start,2),vals
if __name__=='__main__':
 args=[]
 for m in set(m for m,i in testlist()):
    for a,b in [(3,6),(4,3)]:args.append((m,int(sys.argv[2]),a,b))
 args.sort(key=lambda t:(t[0] in (16383,16381,1013631),tt(t[0]).bit_count(),t[0]))
 with get_context('fork').Pool(int(sys.argv[1])) as pool:
    for x in pool.imap_unordered(find,args):print(*x,flush=True)
