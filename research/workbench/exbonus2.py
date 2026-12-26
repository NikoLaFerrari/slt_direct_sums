from pathlib import Path
src=Path('exsolve3.py').read_text()
src=src.replace(" # simple aggregate",''' b2=24*(z==4)-12*(ip>0)*(1-m)
 gap=3*(r['p'](3)-8*r['M'](4))-r['ip'](3)+12*r['M'](4)
 put(3*(r['up'](3)-3*r['p'](3)+r['A'](3))-gap,b2,'bonusHighUp')
 put(3*(r['U'](3)-3*r['N'](3)+r['W'](3))-gap,b2,'bonusHighU')
 for cap in (2,4,8,15):
    put(r['U'](4)-2*r['N'](4)+r['W'](4)+r['C'](4)+cap*(r['ip'](3)-12*r['M'](4)),(1-m)*np.minimum(n,cap),'bonusHigh4')
 # simple aggregate''')
src=src[:src.index(' for skip in [')] +''' for skip in [("loc h","loc c","x ","col"),("loc h","loc c","x ","col","loc extra"),("loc h","loc c"),("loc h","loc c","loc extra"),()]:
    print(skip,solve(P,skip),flush=True)
'''
Path('exsolve4.py').write_text(src)

