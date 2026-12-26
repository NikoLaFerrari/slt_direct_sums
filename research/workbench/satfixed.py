from five_bit_search import encode,GROUPS
from pathlib import Path
from sat_jobs import solver
from multiprocessing import get_context
from collections import Counter
from functools import partial
import time,os,sys,subprocess

def fix(form,rows,union,shattered,u):
 for i,m in enumerate(u):
    for w,x in union((i//3,),(i%3,)).items():form.add(x if m>>w&1 else -x)
def job(z):
 idx,u,sec=z
 path=Path(f'sf-{os.getpid()}.cnf')
 a,b=encode(3,u[0],path,'AA',False,False,2,False,extra=partial(fix,u=u))
 t=time.monotonic()
 p=subprocess.run([solver,'-t',str(sec),str(path)],capture_output=True,text=True)
 if p.returncode==10:Path(f'sf-{idx}.model').write_text(p.stdout)
 return idx,p.returncode,round(time.monotonic()-t,2),a,b
if __name__=='__main__':
 args=[(i,list(map(int,l.split())),int(sys.argv[2])) for i,l in enumerate(open(sys.argv[1]))]
 with get_context('fork').Pool(int(sys.argv[3])) as pool:
    for x in pool.imap_unordered(job,args):print(*x,flush=True)
