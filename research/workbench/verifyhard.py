from ttport import *
def verify(m):
    s=f'TTsp-0-{m}'
    here=Path('tt-proof')/s
    f=here/(s+'.cnf')
    cut=here/(s+'.cut')
    print(m,check(f,cut,log=here/'verified-cut'),flush=True)
if __name__=='__main__':
    runlist=[16381,1013631]
    with get_context('fork').Pool(2) as pool:list(pool.map(verify,runlist))
