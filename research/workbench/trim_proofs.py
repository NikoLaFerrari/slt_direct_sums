from sat_jobs import checker
from pathlib import Path
import subprocess,sys,time,os
from concurrent.futures import ThreadPoolExecutor
def check(*args,log):
    with open(log,'w') as stream:
        r=subprocess.run([checker,*args,'-w'],stdout=stream)
    if r.returncode or 's VERIFIED' not in Path(log).read_text().splitlines():
        print('UNVERIFIED',args,flush=True)
        return False
    return True
def trim(path):
    t=time.monotonic()
    orig=path.stem
    out='minimal/'+orig
    cnf=orig+'.cnf'
    if not check(cnf,path,'-l',out+'.all','-C',log=out+'.check'):return
    count=0
    with open(out+'.all','rb') as f,open(out+'.drat','wb') as g:
        for record in f.read().split(b'\0'):
            if not record:continue
            if record[0]==97:g.write(record+b'\0');count+=1
            else:assert record[0]==100,record[:5]
    ok=check(cnf,out+'.drat','-U',log=out+'.verified')
    print(orig,round(time.monotonic()-t,1),[p.stat().st_size for p in (path,Path(out+'.all'),Path(out+'.drat'))],count,ok,flush=True)
    if ok:Path(out+'.all').unlink()
if __name__=='__main__':
    args=sorted([p for p in Path('.').glob('*.drat') if p.name.startswith(('cut-','dense-','enh-'))],key=lambda p:-p.stat().st_size)
    assert len(args)==25
    with ThreadPoolExecutor(5) as pool:list(pool.map(trim,args))
