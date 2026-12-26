from pathlib import Path
src=Path('filtered4.py').read_text()
src=src.replace('if maximum(w)<12:\n                live[i]&=D[i][2][a]', 'if maximum(w)<16:\n                live[i]&=D[i][2][a]\n            if maximum(w)<12:')
a=src.index('    pts={}')
b=src.index('    sectors.sort',a)
src=src[:a]+src[b:]
a=src.index('                if good:\n                    for R in protected:')
b=src.index('                if good:return labs',a)
src=src[:a]+src[b:]
src=src.replace("'charged'+fn","'less'+fn")
src=src.replace("    ds=json.load(open(fn))","    ds=json.load(open(fn))\n    if not ds:return")
Path('filtered5.py').write_text(src)
