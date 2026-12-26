from pathlib import Path
src=Path('project/three_tags.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Three tags on two ordinary inputs','Line sums and three-input layers').replace('A local DS construction with a group parameter','Rank bounds for pseudocubes and a test for DS constructions').replace('Three tags','Line sums and three-input layers')
s=s.replace(r'\newcommand{\proj}',r'\newcommand{\proj}')
Path('project/line_sums.tex').write_text(s+''.join(Path('load'+i+'.tex').read_text()for i in '12345'))

