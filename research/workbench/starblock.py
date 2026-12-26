from star_aa import *
from satinspect import tt
from functools import partial
strong=[2079295,996159,996223,16381,16383,1013631]
def charges(m,k):
 return {(i,j) for a in range(k) for i in range(5) for j in range(i+1,5) if a in (i,j)}
def reps(m,k):
    g=[tuple(((f[1<<i]^f[0]).bit_length()-1) for i in range(5)) for f in moves() if image(m,f)==m]
    return sorted({min(tuple(sorted(p[i] for i in a)) for p in g) for a in combinations(range(5),k)})
def job(arg):
 m,o,sec=arg
 path=Path(f'starblock_{m}_{os.getpid()}.cnf')
 caps=[([j],2) for j in GROUPS[2] if any(i in j for i in o)]
 a,b=encode(0,m,path,'AA',True,True,constraints=caps)
 t=time.monotonic()
 pr=subprocess.run([solver,'-t',str(sec),str(path)],capture_output=True,text=True)
 return m,tt(m).bit_count(),''.join(map(str,o)),pr.returncode,round(time.monotonic()-t,2),a,b
if __name__=='__main__':
 args=[]
 for m in set(m for m,i in testlist()):
    if tt(m).bit_count()!=int(sys.argv[2]):continue
    for rep in reps(m,1):args.append((m,rep,int(sys.argv[3])))
 with get_context('fork').Pool(int(sys.argv[1])) as pool:
    for x in pool.imap_unordered(job,args):print(*x,flush=True)
