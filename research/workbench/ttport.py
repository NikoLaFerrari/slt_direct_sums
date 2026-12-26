from sat_jobs import solver,checker
from five_bit_search import encode,tasks
import time,os,subprocess,sys
from pathlib import Path
from multiprocessing import get_context
from trim_proofs import check
import hashlib
def job(z):
    q,m,kinds,sec,proof,opts=z
    stem=f'{kinds}{opts}-{q}-{m}'
    root=Path('tt-proof')
    here=root/stem
    here.mkdir(exist_ok=True,parents=True)
    f=here/(stem+'.cnf')
    dr=here/(stem+'.raw')
    final=here/(stem+'.drat')
    if proof and final.exists() and (here/'verified').exists() and 's VERIFIED' in (here/'verified').read_text().splitlines():
        return 'existing',stem
    a,b=encode(q,m,f,kinds,'s' in opts,'p' in opts)
    start=time.monotonic()
    pr=subprocess.run([solver,'-t',str(sec),str(f)]+([str(dr)] if proof else []),capture_output=True,text=True)
    secs=round(time.monotonic()-start,2)
    if pr.returncode!=20 or not proof:
        if pr.returncode==10:(here/'model').write_text(pr.stdout)
        return stem,pr.returncode,secs,a,b
    size=dr.stat().st_size
    cut=here/(stem+'.cut')
    if not check(f,dr,'-l',cut,'-C',log=here/'verified-raw'):return 'error-raw',stem
    with cut.open('rb') as source,final.open('wb') as out:
        for t in source.read().split(b'\0'):
            if not t:continue
            if t[0]==97:out.write(t+b'\0')
            else:assert t[0]==100
    if not check(f,final,'-U',log=here/'verified'):return 'error-trim',stem
    dr.unlink()
    cut.unlink()
    return stem,20,secs,a,b,size,final.stat().st_size,round(time.monotonic()-start,2)
def run(args,n):
    with get_context('fork').Pool(n) as pool:
        for r in pool.imap_unordered(job,args):print(*r,flush=True)
if __name__=='__main__':
    args=[]
    kinds=sys.argv[1]
    n=int(sys.argv[2])
    opts=sys.argv[3]
    sec=int(sys.argv[4])
    extra=list(map(int,sys.argv[5:]))
    for q,m in tasks(Path('verified-planes.txt')):
        if extra and m not in extra:continue
        args.append((q,m,kinds,sec,True,opts))
    run(args,n)
