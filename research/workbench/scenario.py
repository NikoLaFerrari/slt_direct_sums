from pathlib import Path
src=Path('actual.py').read_text().replace('best[255]=100','best[255]=100;best[26194857]=best[26194859]=40;best[28049291]=24').replace('print(\'t\',t,\'min\',z[:10],Counter(x for x,m,p in z).most_common(4))','print(t,z[:2])').replace('8-30+2*k.bit_count()', '4-30+2*k.bit_count()')
exec(src)
