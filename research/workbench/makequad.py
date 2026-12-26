from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','A twelfth power of DS dimension 29').replace('The maximum DS dimension of a product','A twelfth power of DS dimension 29').replace('A sharp direct-sum theorem for ordinary DS dimension','Four vertex colors and the DS dimension of powers')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('quad'+str(i)) for i in range(1,11)])
Path('project/four_color_pairs.tex').write_text(text)
