from sat_jobs import solver,checker
from five_bit_ternary import *
from trim_proofs import check
from multiprocessing import get_context
from collections import Counter
import os,subprocess,time,sys
def get_cnf(rec,f):
    if rec['test']=='merged':return merged_formula(rec,f)
    return initial_formula(rec,f)
def paths(rec):
    if rec['test']=='local':stem='AAsp-0-'+str(rec['mask'])
    else:stem='AAc-'+'-'.join(str(v) for v in rec.values())
    here=Path('tt-proof')/stem
    return here,stem
def job(z):
    rec,sec=z
    here,stem=paths(rec);here.mkdir(exist_ok=True,parents=True)
    f=here/(stem+'.cnf')
    dr=here/(stem+'.raw')
    final=here/(stem+'.drat')
    if (here/(stem+'.cut')).exists() and (here/'verified-cut').exists() and 's VERIFIED' in (here/'verified-cut').read_text().splitlines():
        return 'existing',stem
    if final.exists() and (here/'verified').exists() and 's VERIFIED' in (here/'verified').read_text().splitlines():
        return 'existing',stem
    a,b=get_cnf(rec,f)
    start=time.monotonic()
    pr=subprocess.run([solver,'-t',str(sec),str(f),str(dr)],capture_output=True,text=True)
    secs=round(time.monotonic()-start,2)
    if pr.returncode!=20:
        if pr.returncode==10:(here/'model').write_text(pr.stdout)
        return stem,pr.returncode,secs,a,b
    size=dr.stat().st_size
    cut=here/(stem+'.cut')
    if not check(f,dr,'-l',cut,'-C',log=here/'verified-raw'):return 'error-raw',stem
    if size>18000000:
        if not check(f,cut,log=here/'verified-cut'):return 'error-cut',stem
        dr.unlink()
        return stem,20,secs,a,b,size,cut.stat().st_size,round(time.monotonic()-start,2)
    with cut.open('rb') as source,final.open('wb') as out:
        for t in source.read().split(b'\0'):
            if not t:continue
            if t[0]==97:out.write(t+b'\0')
            else:assert t[0]==100
    if not check(f,final,'-U',log=here/'verified'):return 'error-trim',stem
    dr.unlink()
    cut.unlink()
    return stem,20,secs,a,b,size,final.stat().st_size,round(time.monotonic()-start,2)
if __name__=='__main__':
    args=[]
    cases=initial_tasks(Path('verified-planes.txt')) if 'merged' not in sys.argv else merged_tasks()
    for rec in cases:
        if rec['test']!='local':args.append((rec,int(sys.argv[2])))
    if 'merged' not in sys.argv:
        w={int(l.split()[1]):float(l.split('[')[0].split()[-1]) for l in open('waa30.log')}
        ext={tuple(map(int,l.split()[0].split('-')[1:])):float(l.split()[2]) for l in open('aaext.log')}
        def cost(r):
            if r['test']=='extend':return ext[r['q'],r['mask']]
            if r['test']=='weight':return w[r['mask']]
            return 0
        args.sort(key=lambda t:-cost(t[0]))
    print(Counter(r['test'] for r,t in args),file=sys.stderr)
    with get_context('fork').Pool(int(sys.argv[1])) as pool:
        for r in pool.imap_unordered(job,args):print(*r,flush=True)
