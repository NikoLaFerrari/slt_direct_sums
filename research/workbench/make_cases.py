from pathlib import Path
src=Path('project/search/residual_relaxation.py').read_text()
a=src.index('    if case is not None')
b=src.index('    sizes =',a)
src=src[:a]+'''    if case is not None and (not cut_caps or case not in range(-1, t_count)):
        raise ValueError("use -1 or a possible number of private labels")
'''+src[b:]
src=src.replace('ctx = (0,) * case + (2,) * (len(kinds) - 1 - case)','ctx = (0,) * case + (2,) * (t_count - 1 - case) + (0,) * b').replace('sum((x < 2 for x in u))','sum((x < 2 for x in u[:t_count - 1]))')
src=src[:src.index("if __name__")]
Path('support_cases.py').write_text(src)
