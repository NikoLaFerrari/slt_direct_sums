from pathlib import Path
src=Path('exsolve2.py').read_text()
src=src.replace("    zzs=(z==zz)", '''    zzs=(z==zz)''')
src=src.replace(" # simple aggregate",''' # any unmarked support with no edge
 bonus=8*(z==4)+(ip==0)*(1-m)
 put(r['up'](3)-3*r['p'](3)+r['A'](3),bonus,'bonusUp')
 put(r['U'](3)-3*r['N'](3)+r['W'](3),bonus,'bonusU')
 put(r['U'](4)-2*r['N'](4)+r['W'](4)+r['C'](4)+r['ip'](3)-12*r['M'](4)-r['m'](4)+r['M'](4),n*0,'bonus4')
 put(r['up'](4)-2*r['p'](4)+r['A'](4)+r['ip'](3)-12*r['M'](4),1-m-2*m,'bonus4p') if False else None
 put(r['up'](3)-2*r['p'](3)-r['p'](3)+r['A'](3),bonus,'bonusUp2') if False else None
 # simple aggregate''')
src=src[:src.index(' for skip in [')] +''' for skip in [(),("loc h","loc c","x ","col"),("loc h",),("loc c",)]:
    print(skip,solve(P,skip),flush=True)
'''
Path('exsolve3.py').write_text(src)

