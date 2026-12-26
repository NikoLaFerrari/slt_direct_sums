from tag4sat import *
import subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
def go(d):
 name='m4-'+str(d.pop('key'))
 with open(name+'.log','w') as f1:
    a=build(name+'.cnf',**d)
    t=time.monotonic();k=subprocess.run(['timeout',sys.argv[3],sys.argv[1],name+'.cnf'],stdout=f1)
 print(name,k.returncode,round(time.monotonic()-t,2),a,d,flush=True)
if __name__=='__main__':
 tests=[dict(key=f'{b}{s}-t{t}',b=b,kinds=s,tcap=t) for b in (3,4) for s in ('TTT','PTT','AAT','AAA') for t in (0,1)]
 with ThreadPoolExecutor(int(sys.argv[2])) as pool:list(pool.map(go,tests))
