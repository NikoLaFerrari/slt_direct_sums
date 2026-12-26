from pathlib import Path
src=Path('ord3.cpp').read_text().replace('if((i<16&&!(adj[i][3]&s))||degree(i,s)<2)', 'if(degree(i,s)<2)').replace('int forced=a^b;', 'int forced=0;').replace('a<=255','a<=15').replace('b<=255','b<=15').replace('c<=255','c<=15')
Path('ord2.cpp').write_text(src)
Path('ord2plus.cpp').write_text(Path('ordplus.cpp').read_text().replace('ord3.cpp','ord2.cpp'))
Path('runord2.py').write_text(Path('runord.py').read_text().replace('3*j-6*b-2*t','3*j-4*t').replace('ordpr.txt','ord2.txt').replace(' if float(l.split()[-1])<=0.01',''))
