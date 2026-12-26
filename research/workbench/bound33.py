from costmore import *
from actual import costs,perm3,triple
data,prev=costs()
for g in Path('.').glob('cost33-*.log'):
 v=g.read_text().split();
 if len(v)>5 and v[0]=='NONE':prev[int(v[1])]=max(prev[int(v[1])],int(v[2])+1)
z=[]
for m,(t,n,j,h) in data.items():
 if m==255:continue
 c=[10,8,7,2,-2,-4,-5,-9,-13,-11,-9][t]
 if t==4 and min(perm3(triple(m)))==116:c=-3
 if m==996159:c=6
 b=3*j+c-2*t-1
 if prev[m]<=b and b>=1:z.append((m,b,450))
z.sort(key=lambda t:(t[0] not in [1013631,996159,996223,16383,28036591],t[0]))
print('N',len(z),flush=True)
with ThreadPoolExecutor(int(sys.argv[1])) as pool:list(pool.map(job,z))
