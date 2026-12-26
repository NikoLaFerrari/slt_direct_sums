from grdim import Cube,D,N,U,Path
import sys
nlim=25 if len(sys.argv)<2 else int(sys.argv[1])
for k,p,q in [(None,0,0),(5,0,0),(6,0,0),(5,1,1),(None,5,4),(None,4,4),(None,1,1),(None,None,None)]:
 if p is not None and k is None and (p+q)>D:continue
 c=Cube().init(k,p,q)
 out='solved%d2.dat'%D
 print(D,k,p,q,c.n,len(c.cl),c.solve(nlim,out=out),flush=True)
 if Path(out).exists():break
