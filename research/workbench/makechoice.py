from pathlib import Path
src=Path('project/three_tags.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Three tags on two ordinary inputs','Independent choices on three inputs').replace('A local DS construction with a group parameter','An exact seven-input DS product and a dimension formula').replace('Three tags','Independent choices on three inputs')
s=s.replace(r'\newcommand{\proj}',r'\newcommand{\proj}')
Path('project/choice_cubes.tex').write_text(s+''.join(Path('choice'+i+'.tex').read_text()for i in '123'))

