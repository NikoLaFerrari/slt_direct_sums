from costmore import *
from actual import costs
data,prev=costs()
z=[]
for m,(t,n,j,h) in data.items():
 b=3*j+6-4*t
 if prev[m]<=b and b>=1:z.append((m,b,360))
z.sort(key=lambda t:(t[0] not in [1013631,56077311,54482814,54482815,996159,16383],t[0]))
print('N',len(z),flush=True)
with ThreadPoolExecutor(int(sys.argv[1])) as pool:list(pool.map(job,z))
