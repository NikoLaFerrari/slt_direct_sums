from pathlib import Path
src=Path('project/orbit_bound.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Symmetry in DS product witnesses','Finite diagrams for DS products').replace('An orbit bound on eight inputs','A finite realization theorem').replace('Row symmetries','Transitions and finite covers').replace('21 December','22 December')
s=s.replace(r'\newcommand{\DS}',r'''\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\G}{\Gamma}
\newcommand{\proj}{\pi}
\newcommand{\DS}''')
Path('project/transition_diagrams.tex').write_text(s+Path('diagbody.tex').read_text()+Path('diagextra.tex').read_text()+Path('diagend.tex').read_text())

