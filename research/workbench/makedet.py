from pathlib import Path
src=Path('project/orbit_bound.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Symmetry in DS product witnesses','An orbit determinant for DS dimension').replace('An orbit bound on eight inputs','A restriction on finite tables with many moves').replace('Row symmetries','An orbit determinant').replace('21 December','22 December')
s=s.replace(r'\newcommand{\DS}',r'''\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\orb}{\mathcal O}
\newcommand{\proj}{\pi}
\newcommand{\DS}''')
Path('project/orbit_determinant.tex').write_text(s+Path('detbody.tex').read_text()+Path('detend.tex').read_text().split(r'\end{document}')[0]+Path('detplus.tex').read_text())

