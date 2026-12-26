from run4s import *
from fouru import *
tests=[]
for u,p in sorted(uniq(4),key=lambda z:z[1]):
    t,j,b,n,k,r=p
    tests.append(dict(key=f'c{sys.argv[4]}-{u}',b=4,kinds=sys.argv[4],u=u,vmax=9*(j-t)))
with ThreadPoolExecutor(int(sys.argv[2])) as pool:list(pool.map(go,tests))
