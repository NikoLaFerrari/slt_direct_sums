from pathlib import Path
src=Path('project/three_tags.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Three tags on two ordinary inputs','Squares forced by a spanning family').replace('A local DS construction with a group parameter','A cycle count for tables with many moves').replace('Three tags','Squares and spanning families')
s=s.replace(r'\newcommand{\proj}',r'\newcommand{\proj}')
Path('project/marked_squares.tex').write_text(s+''.join(Path('squaremarks'+i+'.tex').read_text()for i in '123'))

