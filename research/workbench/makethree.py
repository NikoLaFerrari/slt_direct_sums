from pathlib import Path
src=Path('project/orbit_bound.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Symmetry in DS product witnesses','Three tags on two ordinary inputs').replace('An orbit bound on eight inputs','A local DS construction with a group parameter').replace('Row symmetries','Three tags').replace('21 December','22 December')
s=s.replace(r'\newcommand{\DS}',r'''\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\proj}{\pi}
\newcommand{\DS}''')
Path('project/three_tags.tex').write_text(s+Path('threebody.tex').read_text().replace(r'\secpage{Three entries',Path('threeglue.tex').read_text()+r'\secpage{Three entries')+Path('threeend.tex').read_text())

