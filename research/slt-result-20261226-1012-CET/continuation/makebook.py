from pathlib import Path
import re,sys
def get(s):
    return Path('book'+s+'.tex').read_text().strip()+'\n\n'
pgs=sorted([p for p in Path('.').glob('book*.tex') if re.fullmatch(r'book[0-9]+\.tex',p.name)],key=lambda p:int(p.stem[4:]))
pgs[pgs.index(Path('book3.tex'))+1:pgs.index(Path('book3.tex'))+1]=[Path('book3q2.tex'),Path('book3q3.tex')]
content=''.join(get(p.stem[4:]) for p in pgs)
s=get('head')+content+get('cat')
if '--demo' in sys.argv:
    refs=set(re.findall(r"\\(?:go|tpage|maprow)\{([-a-z0-9]+)\}",s))
    titles=set(re.findall(r"\\pg(?:\[0\])?\{([-a-z0-9]+)\}",s))
    s=s.replace(r'\pg[0]{catmain}', '\n'.join(r'\anchorpage{'+tag+'}{1}{Demo}' for tag in sorted(refs-titles))+'\n'+r'\pg[0]{catmain}')
Path('project/direct_sums.tex').write_text(s.rstrip()+'\n')
