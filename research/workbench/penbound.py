from pathlib import Path
f=Path('penstates.py').read_text().replace('def genred(p):','def genred(p,weight):').replace('tuple(D),19,0','tuple(D),weight,0')
f=f[:f.index('def enum(')]
s=Path('penverify.py').read_text();s=s[s.index('features='):];s=s[:s.index('    def fill():')]+s[s.index('    def static():'):];s=s[:s.index("if __name__")];
Path('penboundcore.py').write_text(f+s)
