from pathlib import Path
src=Path('project/three_tags.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Three tags on two ordinary inputs','Cycles at two private inputs').replace('A local DS construction with a group parameter','A graph test for DS tables with high minimum activity').replace('Three tags','Cycles at two private inputs')
s=s.replace(r'\newcommand{\proj}',r'\newcommand{\proj}')
Path('project/private_cycles.tex').write_text(s+''.join(Path('pnet'+i+'.tex').read_text()for i in '1234'))

