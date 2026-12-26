from costmore import *
if __name__=='__main__':
 t=int(sys.argv[3]);plus=int(sys.argv[4]);cap=int(sys.argv[5]);lo=int(sys.argv[6]) if len(sys.argv)>6 else 0;hi=int(sys.argv[7]) if len(sys.argv)>7 else 2000
 args=[]
 for l in open('orbit5.txt'):
    u,m,r,p,j=map(int,l.split());b=3*j-2*t+plus
    if u!=t:continue
    previous=[g for g in Path('.').glob('costwide-*-'+str(m)+'.log') if g.read_text().startswith('NONE ')];w=max([int(g.name.split('-')[1]) for g in previous]+[0])
    if w>=b:continue
    args.append((m,b,cap))
 print('scheduled',len(args),file=sys.stderr)
 with ThreadPoolExecutor(int(sys.argv[1])) as pool:list(pool.map(job,args[lo:hi]))
