import os,subprocess,sys,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
q=int(sys.argv[1]);cap=int(sys.argv[2]);sec=int(sys.argv[3]);tool=sys.argv[4]
def go(r):
 m,b,t,j,n,d=map(int,r[:6]);w=j+15-4*b-2*t
 name=Path(f'axis{cap}-{tool}-{m}-{w}')
 ts=time.monotonic()
 with name.with_suffix('.log').open('w') as f1,name.with_suffix('.err').open('w') as f2:
    p=subprocess.run(['timeout',str(sec),'./'+tool,str(m),str(w),str(cap)],stdout=f1,stderr=f2)
 res=name.with_suffix('.log').read_text().splitlines();print(m,b,t,j,n,d,w,p.returncode,round(time.monotonic()-ts,2),res[0] if res else '',flush=True)

def use(v):
 m,b,t,j,n,d=map(int,v[:6]);w=j+15-4*b-2*t
 x=(m|m>>8|m>>16)&255
 if any(sum(x>>(k^i)&1 for i in [1,2,4])<2 for k in range(8)if x>>k&1):return False
 if float(v[-2])>w+0.001:return False
 old=Path(f'go{cap}-{tool}-{m}-{3*j-6*b-2*t}.log')
 if w<=3*j-6*b-2*t and old.exists() and old.read_text().startswith('NONE'):return False
 return True
lines=[l.split() for l in open('ordpr34.txt' if cap==34 else 'ordpr.txt') if use(l.split())]
print('starting',len(lines),flush=True)
lines.sort(key=lambda t:(int(t[6]),int(t[0])))

if len(sys.argv)>5:lines=[l for l in lines if int(l[0]) in set(map(int,sys.argv[5:]))]
with ThreadPoolExecutor(q) as pool:list(pool.map(go,lines))
