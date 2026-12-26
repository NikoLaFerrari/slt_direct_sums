from gluecheck import *
for p in sys.argv[1:]:
 H=decode(Path(p).read_text().splitlines()[-1],'-' in p)
 assert not any(max(w)>3 for w in H)
 v=[0]*16
 for x,y,a,b,c in H:v[x*4+y]|=1<<(a*16+b*4+c)
 Path(p+'.seed').write_text(' '.join(map(str,v)))
