from pathlib import Path
from collections import Counter
paths=sorted(Path('.').glob('go*-ordlim-*.log'))+sorted(Path('.').glob('go3-ordplus-*.log'))
data={int(t.split()[0]):list(map(int,t.split()[1:7])) for t in open('ordpr.txt')}
for pref in ['go3','go33','go34','go44']:
 pending=sorted(int(p.stem.split('-')[2]) for p in paths if p.stem.split('-')[0]==pref and not p.read_text().startswith('NONE'))
 print(pref,len(pending),sorted(Counter(tuple(data[t][:2]) for t in pending).items()))
 with open(pref+'.pending','w') as f:
    for t in pending:print(t,*data[t],file=f)
for t in [16718619,4159327,8347455,4161372,4144923,2047799,2080699,8355611,2079160,1825752,1776411]:
 print(t,data[t],'/'.join(''.join(f'{j}' for j in range(8)if(t>>(8*i+j))&1) for i in range(3)))
