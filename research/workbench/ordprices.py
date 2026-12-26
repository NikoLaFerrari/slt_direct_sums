from pathlib import Path
src=Path('ordpr.cpp').read_text()
for i,what in [(34,'l.t=l.u&~l.d;'),(44,'l.d=l.u;l.t=0;')]:
 a=src.replace('prices={};','for(auto &l:item){'+what+'}prices={};')
 Path(f'ordpr{i}.cpp').write_text(a)
