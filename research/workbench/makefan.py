from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Covering edges with a pseudocube of spare colors').replace('The maximum DS dimension of a product','Covering edges with a pseudocube of spare colors').replace('A sharp direct-sum theorem for ordinary DS dimension','Graph bounds on the DS dimensions of powers')
h=h.replace('22 December 2026','24 December 2026')
text=''.join([h]+[take('fan'+str(i)) for i in range(1,12)])
Path('project/spare_colors.tex').write_text(text)
