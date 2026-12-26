from pathlib import Path
src=Path('runord.py').read_text()
src=src.replace('w=3*j-6*b-2*t',"w=j+15-4*b-2*t")
src=src.replace("f'go{cap}-", "f'axis{cap}-")
src=src.replace("lines=[l.split() for l in open('ordpr.txt') if float(l.split()[-1])<=0.01]", """
def use(v):
 m,b,t,j,n,d=map(int,v[:6]);w=j+15-4*b-2*t
 x=(m|m>>8|m>>16)&255
 if any(sum(x>>(k^i)&1 for i in [1,2,4])<2 for k in range(8)if x>>k&1):return False
 if float(v[-2])>w+0.001:return False
 old=Path(f'go{cap}-{tool}-{m}-{3*j-6*b-2*t}.log')
 if w<=3*j-6*b-2*t and old.exists() and old.read_text().startswith('NONE'):return False
 return True
lines=[l.split() for l in open('ordpr34.txt' if cap==34 else 'ordpr.txt') if use(l.split())]
print('starting',len(lines),flush=True)
lines.sort(key=lambda t:(int(t[6]),int(t[0])))
""")
Path('runaxis.py').write_text(src)
