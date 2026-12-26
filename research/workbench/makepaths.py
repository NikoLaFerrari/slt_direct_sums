from pathlib import Path
src=Path('project/three_tags.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Three tags on two ordinary inputs','Private inputs and parallel paths').replace('A local DS construction with a group parameter','An obstruction for products of ordinary DS dimension three').replace('Three tags','Private inputs and parallel paths')
s=s.replace(r'\newcommand{\proj}',r'\newcommand{\proj}')
Path('project/private_paths.tex').write_text(s+''.join(Path('paths'+i+'.tex').read_text()for i in '123'))

