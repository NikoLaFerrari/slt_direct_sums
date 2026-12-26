from pathlib import Path
src=Path('ordsat.py').read_text()
a=src.index(' def extra(')
b=src.index(' go(dict(',a)
Path('mixed_cnf.py').write_text('''from tag4sat import *
def local_formula(path,m,kinds,cap):
'''+src[a:b]+''' return build(path,b=3,kinds=kinds,mc=cap,sym=False,extra=extra)
''')
