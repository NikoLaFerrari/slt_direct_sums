from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Moving windows and exact delays in DS powers').replace('The maximum DS dimension of a product','Moving windows and exact delays in DS powers').replace('A sharp direct-sum theorem for ordinary DS dimension','Two infinite families with explicit dimensions at every power')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('win'+str(i)) for i in range(1,14)])
Path('project/cycle_windows.tex').write_text(text)
