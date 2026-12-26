from pathlib import Path
src=Path('project/three_tags.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Three tags on two ordinary inputs','Two tags and one private input').replace('A local DS construction with a group parameter','DS constructions and obstructions to moving slots').replace('Three tags','Two tags and one private input')
s=s.replace(r'\newcommand{\proj}',r'\newcommand{\proj}')
Path('project/private_input.tex').write_text(s+''.join(Path('vpri'+i+'.tex').read_text()for i in '123'))

