from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Three corners without four').replace('The maximum DS dimension of a product','Three corners without four').replace('A sharp direct-sum theorem for ordinary DS dimension','A finite proof by resampling signs')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('fc'+str(i)) for i in range(1,14)])
Path('project/three_corners.tex').write_text(text)
