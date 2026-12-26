from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import time,subprocess,sys
from threading import Lock
lock=Lock()
def job(z):
 m,b,sec=z;tool=sys.argv[2];name=f'{tool}-{b}-{m}'
 diary=Path(name+'.log');old=diary.read_text().splitlines() if diary.exists() else []
 if old and (old[0].startswith('NONE ') or old[0].startswith('FOUND')):
    with lock:print(m,b,'old',old[0],flush=True)
    return
 t=time.monotonic()
 with diary.open('w') as f,open(name+'.err','w') as g:
    k=subprocess.run(['timeout',str(sec),'./'+tool,str(m),str(b)],stdout=f,stderr=g)
 logs=diary.read_text().splitlines()
 with lock:print(m,b,k.returncode,round(time.monotonic()-t,2),logs[0] if logs else '',flush=True)
if __name__=='__main__':
 ms=[int(l.split()[1]) for l in open('orbit5.txt') if l.startswith(sys.argv[3]+' ') and int(l.split()[1])!=255]
 if len(sys.argv)>6:ms=list(map(int,sys.argv[6:]))
 with ThreadPoolExecutor(int(sys.argv[1])) as pool:list(pool.map(job,[(m,int(sys.argv[4]),int(sys.argv[5])) for m in ms]))
