from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Three colors for spare factors in DS powers').replace('The maximum DS dimension of a product','Three colors for spare factors in DS powers').replace('A sharp direct-sum theorem for ordinary DS dimension','Exact limiting rates and a class of eighth power dimension nineteen')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('gate'+str(i)) for i in [*range(1,10),*range(11,16),10]])
Path('project/gated_pairs.tex').write_text(text)
