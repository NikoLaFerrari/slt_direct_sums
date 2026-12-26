from simple7b import *
import subprocess,sys
def get(mode,fn,skip=()):
 P=build(mode,fn)
 pl,start,D=P
 sk=('loc extra','loc cap','loc true','loc j loss','loc inactive2','loc cut proj','loc labels','loc intersections')+skip
 keys=[i for i,t in enumerate(pl.names) if not any(t[0].startswith(k) for k in sk)]
 keep=[i-start for i in keys if i>=start]
 D=D[:,keep]
 D=np.unique(D,axis=0)
 pl.rows=pl.rows[:start]+[pl.rows[k+start] for k in keep]
 pl.names=pl.names[:start]+[pl.names[k+start] for k in keep]
 return (pl,start,D)
if __name__=='__main__':
 for c in map(int,sys.argv[1:]):
    f='qr%d.txt'%c
    with open(f,'w') as stream:subprocess.run(['./qrel',str(c)],stdout=stream,check=True)
    for mode,skip in [('r',('mixed','pure size','loc cut upper')),('r',('loc cut upper',)),('a',())]:
        P=get(mode,f,skip);print(c,mode,len(P[2]),len(skip),solve(P,skip),flush=True)

