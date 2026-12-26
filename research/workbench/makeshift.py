from pathlib import Path
src=Path('project/orbit_bound.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Symmetry in DS product witnesses','Independent shifts in a DS table').replace('An orbit bound on eight inputs','A sharp bound by a forest argument').replace('Row symmetries','Independent shifts').replace('21 December','22 December')
s=s.replace('array,microtype','array,tikz,microtype').replace(r'\newcommand{\DS}',r'''\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\proj}{\pi}
\newcommand{\Z}{\mathbb Z}
\newcommand{\DS}''')
Path('project/independent_shifts.tex').write_text(s+Path('shiftbody.tex').read_text()+Path('shiftend.tex').read_text().split(r'\end{document}')[0]+Path('shift3.tex').read_text())

