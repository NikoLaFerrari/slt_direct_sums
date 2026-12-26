from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','The full compression spectrum').replace('The maximum DS dimension of a product','The full compression spectrum').replace('A sharp direct-sum theorem for ordinary DS dimension','Width three for independent factors')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('corner'+str(i)) for i in range(1,26)])
Path('project/width_three.tex').write_text(text)
