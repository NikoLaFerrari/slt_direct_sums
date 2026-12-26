from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,sys,time
def job(m):
    t=time.monotonic();budget=sys.argv[2];s=sys.argv[3];tool=sys.argv[4] if len(sys.argv)>4 else 'costplane'
    name=f'{tool}-{budget}-{m}'
    with open(name+'.log','w') as f,open(name+'.err','w') as g:
        k=subprocess.run(['timeout',s,'./'+tool,str(m),budget],stdout=f,stderr=g)
    z=Path(name+'.log').read_text().splitlines()
    print(name,k.returncode,round(time.monotonic()-t,2),z[0] if z else '',flush=True)
ms=[int(l.split()[1]) for l in open('orbit5.txt') if l.startswith('1 ') and int(l.split()[1])!=255]
with ThreadPoolExecutor(int(sys.argv[1])) as pool:
 list(pool.map(job,ms))
