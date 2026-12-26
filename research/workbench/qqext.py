from ttport import *
from qqtest import encode
def ext(z):
    m,t,sec=z
    stem='qqt-'+str(m)
    here=Path('tt-proof')/stem;here.mkdir(exist_ok=True,parents=True)
    f=here/(stem+'.cnf')
    a,b=encode(4,m,f,'QT',True,False,t,True)
    now=time.monotonic()
    pr=subprocess.run([solver,'-t',str(sec),str(f)],capture_output=True,text=True)
    secs=round(time.monotonic()-now,2)
    if pr.returncode==10:(here/'model').write_text(pr.stdout)
    return stem,pr.returncode,secs,a,b
if __name__=='__main__':
    args=[]
    cases={int(l.split()[1]):int(l.split()[0]) for l in open('verified-planes.txt')}
    for ln in open('ttQT.log'):
        name,r,*_=ln.split()
        if r=='20':continue
        m=int(name.split('-')[-1])
        args.append((m,cases[m],int(sys.argv[2])))
    with get_context('fork').Pool(int(sys.argv[1])) as pool:
        for r in pool.imap_unordered(ext,args):print(*r,flush=True)
