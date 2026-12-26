from pathlib import Path
src=Path('project/three_tags.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Three tags on two ordinary inputs','Two switches with a shared color').replace('A local DS construction with a group parameter','Constructions for the eight-input DS product problem').replace('Three tags','Two switches and a color')
s=s.replace('array,microtype','array,tikz,microtype').replace(r'\newcommand{\proj}',r'\newcommand{\proj}')
Path('project/shared_color.tex').write_text(s+''.join(Path('shar'+i+'.tex').read_text()for i in '12345'))
