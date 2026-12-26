from qtport import *
def extension(z):
    q,m,t,sec=z
    stem='aa-'+str(q)+'-'+str(m)
    here=Path('tt-proof')/stem;here.mkdir(exist_ok=True,parents=True)
    f=here/(stem+'.cnf')
    a,b=encode(q,m,f,'AA',True,False,t,False)
    now=time.monotonic()
    pr=subprocess.run([solver,'-t',str(sec),str(f)],capture_output=True,text=True)
    secs=round(time.monotonic()-now,2)
    if pr.returncode==10:(here/'model').write_text(pr.stdout)
    return stem,pr.returncode,secs,a,b
def extlist():
    for ln in open('ttAA.log'):
        name,r,*_=ln.split()
        if r=='20':continue
        m=int(name.split('-')[-1])
        for q in range(3,10//costs[m]+1):yield q,m,costs[m]
if __name__=='__main__':
    args=[]
    done=set()
    for f in sys.argv[3:]:
        for l in open(f):
            n,c,*_=l.split()
            if c=='20':done.add(n)
    for q,m,t in sorted(extlist(),key=lambda z:(z[2],z[1],z[0])):
        if 'aa-'+str(q)+'-'+str(m) not in done:args.append((q,m,t,int(sys.argv[2])))
    with get_context('fork').Pool(int(sys.argv[1])) as pool:
        for r in pool.imap_unordered(extension,args):print(*r,flush=True)
