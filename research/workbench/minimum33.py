from five_bit_search import encode,shattered_pairs
from pathlib import Path
import tempfile,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
def go(m):
 bound=len(shattered_pairs(m))*3
 lo,hi=0,45
 with tempfile.TemporaryDirectory(dir='.') as tmp:
    path=Path(tmp)/'f.cnf'
    while lo<hi:
        w=(lo+hi)//2
        result=encode(0,m,path,'AA',constraints=[(shattered_pairs(m),w)])
        k=subprocess.run(['timeout','120',sys.argv[1],str(path)],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        print(m,w,k.returncode,flush=True)
        if k.returncode==20:lo=w+1
        elif k.returncode==10:hi=w
        else:return
 print('MIN',m,hi,hi-bound,flush=True)
with ThreadPoolExecutor(5) as pool:list(pool.map(go,[996159,996223,1013631,16383,56077311,54482814,54482815,28049323,20949951]))
