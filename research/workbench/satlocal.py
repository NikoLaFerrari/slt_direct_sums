from satplane import *
from multiprocessing import get_context
import time,os
def one(z):
 shape,u,limit=z
 path='slt-local-'+str(os.getpid())
 a,b,vs=gen(shape,path+'.cnf',u,10,True,True)
 start=time.monotonic()
 from sat_jobs import solver
 import subprocess
 pr=subprocess.run([solver,'-t',str(limit),path+'.cnf'],capture_output=True,text=True)
 sec=round(time.monotonic()-start,2)
 if pr.returncode==10:
    ans={int(x) for l in pr.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
    S=[sum(1<<w for (k,w),i in vs.items() if k==h and i in ans) for h in sorted(set(h for (h,w) in vs))]
 else:S=[]
 return shape,u,pr.returncode,sec,a,b,' '.join(map(str,S))
if __name__=='__main__':
    shapes=sys.argv[1]
    pool=get_context('fork').Pool(int(sys.argv[2]))
    sec=int(sys.argv[3])
    cases=[]
    for ln in open('orbit5.txt'):
        t,u,n,h,j=map(int,ln.split())
        if int(sys.argv[4])<=t<=int(sys.argv[5]):cases.append((shapes,u,sec))
    for res in pool.imap_unordered(one,cases):print(*res,flush=True)
    pool.close();pool.join()
