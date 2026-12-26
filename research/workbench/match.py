from actual import *
data,b=costs()
for g in Path('.').glob('cost33-*.log'):
 v=g.read_text().split();
 if len(v)>5 and v[0]=='NONE':b[int(v[1])]=max(b[int(v[1])],int(v[2])+1)
x=triple(996159);scores=defaultdict(list)
for m,(t,n,j,h) in data.items():
 if t==4 and b[m]-3*j+8<=-3:
    scores[min(perm3(triple(m)))].append(m)
print({k:len(v) for k,v in scores.items()})
for k,v in scores.items():
 print(k,v[:9],{l:sum(not p&x and (1023^p^x) in perm3(l) for p in perm3(k)) for l in scores})
