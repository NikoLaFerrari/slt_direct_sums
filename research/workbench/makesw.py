from pathlib import Path
src=Path('project/orbit_bound.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Symmetry in DS product witnesses','A graph test for DS product constructions').replace('An orbit bound on eight inputs','Two tags with one private input').replace('Row symmetries','Moving between slots').replace('21 December','22 December')
s=s.replace('array,microtype','array,tikz,microtype').replace(r'\newcommand{\DS}',r'''\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\proj}{\pi}
\newcommand{\DS}''')
Path('project/switch_graphs.tex').write_text(s+Path('swbody.tex').read_text()+Path('swend.tex').read_text())
