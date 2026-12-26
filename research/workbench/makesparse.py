from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Compression rates and local covers').replace('The maximum DS dimension of a product','Compression rates and local covers').replace('A sharp direct-sum theorem for ordinary DS dimension','Integer growth rates and a separation for partial classes')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('sparse'+str(i)) for i in [1,10,11,12,2,3,4,5,6,7,8,9]])
Path('project/sparse_compression.tex').write_text(text)
