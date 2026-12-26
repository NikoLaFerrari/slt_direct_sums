"""Finite local search. All completed cases and verification logs are retained."""
from pathlib import Path
import os,subprocess,sys,time,shutil,json,hashlib,traceback
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path('project/search').resolve()))
import aacases,trim_proofs
from mixed_cnf import local_formula
root=Path('offline/results')
aacases.solver=str(Path('offline/solvers/cadical').resolve())
trim_proofs.checker=str(Path('offline/solvers/drat-trim').resolve())
def paths(rec):
    name=f"{rec['k']}-{rec['m']}-{rec['w']}"
    return root/name,name
def cnf(rec,path):return local_formula(path,rec['m'],rec['k'],rec['w'])
aacases.paths=paths
aacases.get_cnf=cnf
def say(*s):
    print(time.strftime('%Y-%m-%d %H:%M:%S'),*s,flush=True)
def write(path,data):
    q=path.with_suffix('.writing')
    q.write_text(json.dumps(data,sort_keys=True)+'\n')
    q.replace(path)
def run(k,m,w,sec):
    rec=dict(k=k,m=m,w=w)
    dr,stem=paths(rec)
    if (dr/'outcome.json').exists():
        old=json.loads((dr/'outcome.json').read_text())
        if old.get('verified') or old.get('model') or old['seconds']>=sec:return
    if shutil.disk_usage(root).free < (8<<30):raise RuntimeError('Low disk space')
    say('running',stem,sec)
    result=aacases.job((rec,sec))
    meta=dict(**rec,seconds=sec,result=result)
    meta['verified']=result[0]=='existing' or result[1]==20
    meta['model']=(dr/'model').exists()
    if meta['verified']:
        proof=dr/(stem+'.drat')
        if not proof.exists():proof=dr/(stem+'.cut')
        meta['bytes']=proof.stat().st_size
        meta['sha256']=hashlib.file_digest(proof.open('rb'),'sha256').hexdigest()
    else:
        (dr/(stem+'.raw')).unlink(missing_ok=True)
    write(dr/'outcome.json',meta)
    say('verified' if meta['verified'] else 'check',*result)
def completed(p):
    if not p.exists():return False
    lines=p.read_text().splitlines()
    return len(lines)>1 and lines[0].startswith('starting ') and len(lines)-1>=int(lines[0].split()[1])
def dynamic_candidates(q):
    label='TTQ' if q==34 else 'TTT'
    tool='ordlim' if q==34 else 'ordplus'
    for l in open('ordpr34.txt' if q==34 else 'ordpr.txt'):
        m,b,t,j,n,d,r=map(int,l.split()[:7]);u=(m|m>>8|m>>16)&255
        if any(sum(u>>(i^x)&1 for i in [1,2,4])<2 for x in range(8)if u>>x&1):continue
        old=3*j-6*b-2*t
        z=j+15-4*b-2*t
        w=z if q==34 else max(old,j+13-4*b-2*t)
        if float(l.split()[-2])>w+0.001:continue
        if any(B>=w and p.exists() and p.read_text().startswith('NONE') for B,p in [
              (old,Path(f'go{q}-{tool}-{m}-{old}.log')),(z,Path(f'axis{q}-{tool}-{m}-{z}.log'))]):continue
        yield r,label,m,w
def attempt(k,m,w,sec):
    try:run(k,m,w,sec)
    except Exception:traceback.print_exc()
def main():
    say('Local offline batch',os.getpid(),sorted(os.sched_getaffinity(0)),'nice',os.nice(0))
    probe=Path('ordlow.log')
    # The other single solver retains this CPU slot through its last case.
    while len(probe.read_text().splitlines())<6 and time.time()-probe.stat().st_mtime<350:
        time.sleep(8)
    tasks=[list(map(int,l.split())) for l in open('go3.pending')]
    for m,b,t,j,n,d,r in tasks:attempt('TTT',m,3*j-6*b-2*t,450)
    for sec in (300,1200):
        for q in (34,3):
            todo=list(dynamic_candidates(q))
            say('unresolved grids',q,len(todo))
            for r,k,m,w in sorted(todo,key=lambda e:(e[0],e[2])):
                # An overlapping grid check may have finished in the meantime.
                if (r,k,m,w) in dynamic_candidates(q):attempt(k,m,w,sec)
    # Relax both nondistinguished ternary tags to arbitrary ternary labels.
    for m,b,t,j,n,d,r in tasks:attempt('TAA',m,3*j-6*b-2*t,600)
    say('Local batch finished')
if __name__=='__main__':main()
