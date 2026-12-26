from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Product bounds for list compression').replace('The maximum DS dimension of a product','Product bounds for list compression').replace('A sharp direct-sum theorem for ordinary DS dimension','Compression and direct products with arbitrary labels')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('caps'+str(i)) for i in range(1,18)])
Path('project/compression_products.tex').write_text(text)
