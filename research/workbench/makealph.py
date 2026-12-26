from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','The cost of extremal powers in sparse DS classes').replace('The maximum DS dimension of a product','The cost of extremal powers in sparse DS classes').replace('A sharp direct-sum theorem for ordinary DS dimension','Tight input, function and label bounds')
h=h.replace("22 December 2026","23 December 2026")
text=''.join([h]+[take('alph'+str(i)) for i in [1,2,3,4,12,5,6,7,8,9,10,11]])
Path('project/sparse_powers.tex').write_text(text)
