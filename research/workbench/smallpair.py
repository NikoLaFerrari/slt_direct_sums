from pairtest import encode,GROUPS
from inspectqt import *
from ttport import solver
from multiprocessing import get_context
import time,os,subprocess
def test(arg):
 k,u,js,l,sec=arg
 stem=Path('tt-proof')/('test-'+str(l)+'-'+str(u)+'-'+str(os.getpid()))
 cnf=stem.with_suffix('.cnf')
 pp=[GROUPS[2][j] for j in js]
 a,b=encode(0,u,cnf,k,True,True,constraints=[(pp,l)])
 t=time.monotonic()
 pr=subprocess.run([solver,'-t',str(sec),str(cnf)],capture_output=True,text=True)
 vals=[]
 if pr.returncode==10:
    model={int(x) for l in pr.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
    idx=1;qs=[]
    for h in product(*(range(4 if x in 'QU' else 3) for x in k)):
        s=0
        for w in bits(u):
            if idx in model:s|=1<<w
            idx+=1
        qs.append(profile(s))
    vals=[sum(q>>j&1 for q in qs) for j in range(10)]
 return k,u,js,l,pr.returncode,round(time.monotonic()-t,2),vals
if __name__=='__main__':
    args=[]
    for u in [996159,996223,16383,16381]:
        for j in bits(profile(u)):
            args.append(('AA',u,(j,),3,100))
        args.append(('AA',u,tuple(bits(profile(u))),profile(u).bit_count()+13,200))
    for k in ('AA','QT'):
        for u,d in load(k):
            if u in [996159,996223] and k=='AA':continue
            args.append((k,u,tuple(bits(profile(u))),profile(u).bit_count()+(13 if k=='AA' else 12),100))
    with get_context('fork').Pool(6) as pool:
        for x in pool.imap_unordered(test,args):print(*x,flush=True)
