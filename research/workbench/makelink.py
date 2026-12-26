from pathlib import Path
src=Path('project/orbit_bound.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Symmetry in DS product witnesses','A square complex for six-input DS tables').replace('An orbit bound on eight inputs','Two private inputs and bounds on thin projections').replace('Row symmetries','Six-input tables').replace('21 December','22 December')
s=s.replace('array,microtype','array,tikz,microtype').replace(r'\newcommand{\DS}',r'''\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\proj}{\pi}
\newcommand{\DS}''')
Path('project/six_input_cycles.tex').write_text(s+''.join(Path(t+'.tex').read_text() for t in ['square0','linkintro','square1','linklocal'])+Path('linkend.tex').read_text())

