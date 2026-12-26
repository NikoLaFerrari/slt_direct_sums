from pathlib import Path
src=Path("port.cpp").read_text()
i=src.index(' if(mode&1)h.val');j=src.index(' u pool',i)
src=src[:i]+''' int bad0=0,base=0;
 for(int k=0;k<a*b;k++) {
   auto m=def[k]&((pairs&prmask[2][0])|allpos);bad0+=popcount(m);
   if(m)base++;
 }
 h.val+=penalty*bad0+.022*base;
'''+src[j:]
i=src.index(' double keep=h.val');j=src.index(' return h;',i)
src=src[:i]+''' h.val+=0.00015*countall(layers,a*b);
 h.ne=bad0;
 if(countall(layers,a*b)<72)h.val+=1.2;
'''+src[j:]
src=src.replace("if(g.val==0)","if(g.ok==5&&g.ne==0&&g.used)").replace('else h.val+=0.7+double(last)/before;', 'else h.val+=.13+.48*double(last)/before+.003*last;')
src=src.replace('if(k<15){','''if(k<7){
  int d=i-i%3;
  int p=randn(3),q=randn(2);if(q>=p)q++;
  u t=v[d+p]|v[d+q];
  if(t){
    u x=randn(10)<4?pick():t;
    if((!t||randn(5))&&(!((v[d+p]^x))||isgraph(v[d+p]^x))&&(!(v[d+q]^x)||isgraph(v[d+q]^x))){v[d+p]^=x;v[d+q]^=x;return;}
  }
 }
 if(k<15){''')
Path('ptag.cpp').write_text(src)
import sys
sys.path.insert(0,'project/search')
import two_tag_construction as tc
for i,table in enumerate([tc.TABLE,tc.FOUR_MOVES,tc.VARIANT]):
 Path('ptag'+str(i)+'.data').write_text('\n'.join(f'{k} {v}'for k,v in table.items()))
