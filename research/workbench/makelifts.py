from pathlib import Path
src=Path('project/orbit_bound.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Symmetry in DS product witnesses','Linear equations for DS product constructions').replace('An orbit bound on eight inputs','Lifting a graph of moves').replace('Row symmetries','Linear lifts').replace('21 December','22 December')
s=s.replace(r'\newcommand{\DS}',r'''\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\proj}{\pi}
\newcommand{\DS}''')
Path('project/linear_lifts.tex').write_text(s+Path('liftsbody.tex').read_text()+Path('liftsend.tex').read_text())

