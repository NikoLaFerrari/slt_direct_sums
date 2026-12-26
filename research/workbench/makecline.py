from pathlib import Path
src=Path('project/three_tags.tex').read_text()
s=src[:src.index(r'{\color{navy}\LARGE')].replace('Three tags on two ordinary inputs','Independent cycles on a line').replace('A local DS construction with a group parameter','A local rank criterion for DS products').replace('Three tags','Independent cycles on a line')
s=s.replace(r'\newcommand{\proj}',r'\newcommand{\proj}')
Path('project/cycle_lines.tex').write_text(s+''.join(Path('cline'+i+'.tex').read_text()for i in '12345'))

