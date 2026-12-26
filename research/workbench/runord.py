import os,subprocess,sys,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
q=int(sys.argv[1]);cap=int(sys.argv[2]);sec=int(sys.argv[3]);tool=sys.argv[4]
def go(r):
 m,b,t,j,n,d=map(int,r[:6]);w=3*j-6*b-2*t
 name=Path(f'go{cap}-{tool}-{m}-{w}')
 ts=time.monotonic()
 with name.with_suffix('.log').open('w') as f1,name.with_suffix('.err').open('w') as f2:
    p=subprocess.run(['timeout',str(sec),'./'+tool,str(m),str(w),str(cap)],stdout=f1,stderr=f2)
 res=name.with_suffix('.log').read_text().splitlines();print(m,b,t,j,n,d,w,p.returncode,round(time.monotonic()-ts,2),res[0] if res else '',flush=True)
lines=[l.split() for l in open('ordpr.txt') if float(l.split()[-1])<=0.01]
if len(sys.argv)>5:lines=[l for l in lines if int(l[0]) in set(map(int,sys.argv[5:]))]
with ThreadPoolExecutor(q) as pool:list(pool.map(go,lines))
