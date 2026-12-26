from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Rectangular lists in product compression').replace('The maximum DS dimension of a product','Rectangular lists in product compression').replace('A sharp direct-sum theorem for ordinary DS dimension','Query dependence and VC dimension in product decoders')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('rect'+str(i)) for i in range(1,16)])
Path('project/rectangular_compression.tex').write_text(text)
