from satlocal import *
done={}
from pathlib import Path
for name in sys.argv[1:]:
    for l in Path(name).read_text().splitlines():
        p=l.split()
        if p[2]=='10' or p[2]=='20':done[int(p[1])]=int(p[2])
args=[('TT',int(row.split()[1]),300) for row in open('orbit5.txt') if int(row.split()[0])<=3 and int(row.split()[1]) not in done]
with get_context('fork').Pool(5) as pool:
    for r in pool.imap_unordered(one,args):print(*r,flush=True)
