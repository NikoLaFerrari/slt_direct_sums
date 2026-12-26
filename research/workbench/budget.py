from pathlib import Path
src=Path('filtered8.py').read_text()
i=src.index('    if not all(live):return \'level\'')
src=src[:i]+'''    for i,parts in enumerate(sets):
        costs=[sum(weights[t] for t in w) for w in parts]
        remaining=0
        for ai in bits(live[i]):
            add=sum(max(0,(cut if D[i][3][a]>>ai&1 else 0)-c, (0 if D[i][2][a]>>ai&1 else 16)-c) for a,c in enumerate(costs))
            if add<spare:remaining|=1<<ai
        live[i]&=remaining
''' +src[i:]
src=src.replace('if not cases:r=\'parity\'', 'open(f"keep{cut}-{n}.txt","a").write(json.dumps(T)+"\\n")\n            if not cases:r="parity"')
src=src.replace("    for T in combinations_T(*map(int,str(n)),cut):","    for T in combinations_T(*map(int,str(n)),cut):")
src=src.replace('fixsimple{','budget{')
Path('filtered10.py').write_text(src)
