from costmore import *
import math
if __name__=='__main__':
 t=int(sys.argv[3]);q=int(sys.argv[4]);cap=int(sys.argv[5]);lo=int(sys.argv[6]) if len(sys.argv)>6 else 0;hi=int(sys.argv[7]) if len(sys.argv)>7 else 100000
 args=[]
 prev={}
 for pat in ['costwide-*-*.log','costplane-*-*.log','costanchors-*-*.log','costauto-*-*.log','costfast-*-*.log']:
    for g in Path('.').glob(pat):
        if g.stat().st_size>10000:continue
        out=g.read_text()
        if out.startswith('NONE '):
            v=out.split()
            if len(v)>=6:prev[int(v[1])]=max(prev.get(int(v[1]),0),int(v[2]))
 for l in open('orbitall.txt'):
    u,m,r,p,j=map(int,l.split());b=3*j+q-1
    if u!=t or b<1 or m==255:continue
    w=prev.get(m,0)
    if w>=b:continue
    args.append((m,b,cap))
 print('scheduled',len(args),file=sys.stderr)
 with ThreadPoolExecutor(int(sys.argv[1])) as pool:list(pool.map(job,args[lo:hi]))
