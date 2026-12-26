from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,time,subprocess,sys
solver='/tmp/slt-latex.EOtXg8b7/cadical-rel-2.2.1/build/cadical'
checker='/tmp/slt-latex.EOtXg8b7/drat-trim'
def run(stem,seconds,proof=True,extra=()):
    files=[stem+'.cnf']+([stem+'.drat'] if proof else [])
    start=time.monotonic()
    with open(stem+'.log','w') as stream:
        r=subprocess.run([solver,'-t',str(seconds),*extra,*files],stdout=stream)
    print(stem, r.returncode,round(time.monotonic()-start,1),flush=True)
    if r.returncode==20 and proof:
        with open(stem+'.check','w') as stream:
            c=subprocess.run([checker,*files],stdout=stream)
        assert not c.returncode and 's VERIFIED' in Path(stem+'.check').read_text().splitlines()
        print(stem,'verified',round(time.monotonic()-start,1),flush=True)
    if r.returncode!=20 and proof:
        Path(stem+'.drat').unlink(missing_ok=True)
    return r.returncode
def run_case(item):
    from support_cases import encode
    k,case,sec=item
    stem=f'cut-{k}-{case}'
    data=encode(k,stem+'.cnf',True,False,True,case,True)
    print(stem,data,flush=True)
    return run(stem,sec)
if __name__=='__main__':
    args=[(k,i,int(sys.argv[1])) for k in sys.argv[2:] for i in range(-1,k.count('T'))]
    with ThreadPoolExecutor(7) as pool:list(pool.map(run_case,args))
