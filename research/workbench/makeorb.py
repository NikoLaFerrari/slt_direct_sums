from pathlib import Path
src=Path('project/two_tag_construction.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('A two-tag construction for DS products','Symmetry in DS product witnesses').replace('A local three-dimensional template and four seven-position witnesses','An orbit bound on eight inputs').replace('A two-tag construction','Row symmetries').replace('booktabs,','booktabs,array,')
Path('project/orbit_bound.tex').write_text(s+Path('orbbody.tex').read_text()+Path('orbend.tex').read_text())
