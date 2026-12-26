from pathlib import Path
src=Path('v4tables.cpp').read_text()
src=src.replace('cnt distr[800][10];',Path('v4full.txt').read_text()+'\ncnt distr[800][10];')
src=src.replace('v4pass.dat','dpass.dat').replace('nextbin("dpass.dat','nextbin("tpass.dat')
src=src.replace('        nov[0][s][bl.c]++;','        if(!full4.search(d))continue;\n        nov[0][s][bl.c]++;')
Path('v4full.cpp').write_text(src)
