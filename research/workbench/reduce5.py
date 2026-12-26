from pathlib import Path
src=Path('simple7.py').read_text()
src=src[:src.index(' ks=range(6)')]+''' le(40*M(5),U(2)+8*p(5)-4*C(5)-8*(m(5)-M(5)),'lift 5')
 le(48*M(5),U(2)+8*p(5)+8*(p(5)-C(5)),'lift 5b') if False else None
'''+src[src.index(' le(2*N(4)'):]
Path('simple7b.py').write_text(src)
src=Path('relax7.py').read_text().replace('from simple7 import','from simple7b import')
Path('free7.py').write_text(src)

