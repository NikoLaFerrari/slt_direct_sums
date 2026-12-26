from costmore import *
import math
if __name__=='__main__':
 t=int(sys.argv[3]);q=float(sys.argv[4]);extra=int(sys.argv[5]);cap=int(sys.argv[6]);lo=int(sys.argv[7]) if len(sys.argv)>7 else 0;hi=int(sys.argv[8]) if len(sys.argv)>8 else 100000
 args=[]
 for l in open('orbitall.txt'):
    u,m,r,p,j=map(int,l.split());b=math.ceil(3*j+10-q*t-1+extra)
    if u!=t or 2*j<=q*t-10 or b<1 or m==255:continue
    previous=[g for g in Path('.').glob('cost*-*-'+str(m)+'.log') if g.read_text().startswith('NONE ')];w=max([int(g.name.split('-')[1]) for g in previous]+[0])
    if w>=b:continue
    args.append((m,b,cap))
 print('scheduled',len(args),file=sys.stderr)
 with ThreadPoolExecutor(int(sys.argv[1])) as pool:list(pool.map(job,args[lo:hi]))
