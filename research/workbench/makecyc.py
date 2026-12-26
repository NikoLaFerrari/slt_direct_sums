from pathlib import Path
src=Path('project/two_tag_construction.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('A two-tag construction for DS products','Three shared inputs suffice for a DS gain').replace('A local three-dimensional template and four seven-position witnesses','A construction and an obstruction on products of cycles').replace('A two-tag construction','Products of cycles').replace('booktabs,','booktabs,array,tikz,')
Path('project/cycle_products.tex').write_text(s+Path('cycbody.tex').read_text()+Path('cycend.tex').read_text())
