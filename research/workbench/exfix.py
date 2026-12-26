from pathlib import Path
src=Path('exsolve.py').read_text()
src=src.replace("    zzs=(z==zz)", '''    zzs=(z==zz)
    put(r["B"]["z"](zz),m*zzs,'z match',True)''')
src=src.replace('if __name__',"""if __name__""")
Path('exsolve2.py').write_text(src)
src=Path('excolor2.py').read_text()
src=src[:src.index(' g=[u for u in g')] + src[src.index(' def sumg'):]
Path('excolor2.py').write_text(src)

