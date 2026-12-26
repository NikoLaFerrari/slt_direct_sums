from pathlib import Path
from collections import Counter
import json
s=Path('project/shared_color.tex').read_text()
s=s[:s.index(r'{\color{navy}\LARGE')].replace('Two switches with a shared color','Eight inputs from two classes of ordinary DS dimension three').replace('Two switches and a color','Eight inputs')
s+=''.join(Path('exp8'+i+'.tex').read_text()for i in '123')
p,T,l,m=json.loads('null'),*json.loads(Path('best39.json').read_text())[-3:]
a=[str(i)+' & '+','.join(map(str,g))+' & '+','.join(map(str,h))for i,(g,h)in zip(l,T)]+[' & & ']
s=s.replace('SHIFTS','\n'.join(u+' & '+v+r'\\' for u,v in zip(a,a[13:])))
c=Counter(int(t.split()[4])for t in Path('best39.log').read_text().splitlines()if t[:4].isdigit()and ' projected 'in t)
print(c)
assert sum(c.values())==35
s=s.replace('ROUNDHIST',' & '.join(str(c[i])for i in sorted(c))+' &35')
Path('project/explicit_eight.tex').write_text(s)

