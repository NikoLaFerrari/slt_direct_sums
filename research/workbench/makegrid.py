from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Graph dimension of powers').replace('The maximum DS dimension of a product','Graph dimension of powers').replace('A sharp direct-sum theorem for ordinary DS dimension','Two logarithmic terms and the classification at dimension one')
text=''.join([h]+[take('grid'+str(i)) for i in list(range(1,15))+[16,17,18,19,20,21,15]])
Path('project/graph_powers.tex').write_text(text.replace('22 December 2026','23 December 2026'))
