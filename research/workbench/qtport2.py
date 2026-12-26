from sat_jobs import solver,checker
from pairtest import encode,tasks,GROUPS
import time,os,subprocess,sys
from pathlib import Path
from multiprocessing import get_context
from trim_proofs import check
import hashlib
def job(z):
    q,m,kinds,sec,proof,opts=z
    stem=f'QTz-{q}-{m}'
    root=Path('tt-proof')
    here=root/stem
    here.mkdir(exist_ok=True,parents=True)
    f=here/(stem+'.cnf')
    dr=here/(stem+'.raw')
    final=here/(stem+'.drat')
    if proof and (here/(stem+'.cut')).exists() and (here/'verified-cut').exists() and 's VERIFIED' in (here/'verified-cut').read_text().splitlines():
        return 'existing',stem
    if proof and final.exists() and (here/'verified').exists() and 's VERIFIED' in (here/'verified').read_text().splitlines():
        return 'existing',stem
    if q:
        a,b=encode(q,m,f,kinds,True,False,costs[m],True)
    else:
        from satinspect import profile,bits
        js=[GROUPS[2][j] for j in bits(profile(m))]
        a,b=encode(0,m,f,kinds,True,True,constraints=[(js,35)])
    start=time.monotonic()
    pr=subprocess.run([solver,'-t',str(sec),str(f)]+([str(dr)] if proof else []),capture_output=True,text=True)
    secs=round(time.monotonic()-start,2)
    if pr.returncode!=20 or not proof:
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
def run(args,n):
    with get_context('fork').Pool(n) as pool:
        for r in pool.imap_unordered(job,args):print(*r,flush=True)
costs={int(l.split()[1]):int(l.split()[0]) for l in open('verified-planes.txt')}
def tasklist():
    cases={int(l.split()[0].split('-')[-1]):int(l.split()[1]) for l in open('ttQT.log')}
    assert len(cases)==154
    for m,t in costs.items():
        if t<=2:yield (0 if cases[m]==20 else 4,m)
if __name__=='__main__':
    args=[]
    direct=[1012575,2061151,2079295,18852795,28036527,996159,2045759]
    for q,m in tasklist():
        if not q:continue
        args.append((4 if m in direct else 0,m,'QT',int(sys.argv[2]),True,'sp'))
    times={int(l.split()[1]):float(l.split('[')[0].split()[-1]) for l in open('test35.log')}
    times.update({int(l.split()[0].split('-')[1]):float(l.split()[2]) for l in open('qqext.log') if int(l.split()[0].split('-')[1]) in direct})
    args.sort(key=lambda t:-times[t[1]])
    run(args,int(sys.argv[1]))
