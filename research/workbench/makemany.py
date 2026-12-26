from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Sharp bounds for the DS dimension of finite products').replace('The maximum DS dimension of a product','The DS dimension of finite products')
s2=s[s.index(r'\secpage{Definitions'):s.index(r'\head{Fixing')]
s3=take('sharp2').split(r'\secpage{From the system')[0]
s5=take('sharp5')
refs=s5[s5.index(r'\begingroup\small'):]
refs=refs.replace('Theorems 6.1 and 6.2, Section 7 and Appendix D','Theorem 6.2, Lemma D.1 and Proposition D.3')
text=''.join([h,take('many1'),s2,take('many2'),s3,take('many3'),take('many4'),take('many5'),take('sharp3'),take('sharp4'),take('many7'),take('many6'),refs])
Path('project/many_ds_products.tex').write_text(text)
