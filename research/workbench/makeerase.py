from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Product widths for total classes on finite alphabets').replace('The maximum DS dimension of a product','Product widths for total classes on finite alphabets').replace('A sharp direct-sum theorem for ordinary DS dimension','Erasure costs, prescribed PAC widths and joint spectra')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('erase'+str(i)) for i in range(1,17)])
Path('project/finite_label_compression.tex').write_text(text)
