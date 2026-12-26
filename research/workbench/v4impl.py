from pathlib import Path
src=Path('v4enum.cpp').read_text()
src='#include <unordered_set>\n'+src.replace('struct Pair{',Path('v4cc.txt').read_text()+'\nstruct Pair{')
src=src[:src.index('    void found')]+Path('v4found.txt').read_text()+src[src.index('    void pick'):]
src=src.replace('int id=0;','int id=0;filt.init();')
src=src.replace('cnt r=p.go(k);','fill(passed,passed+4,0);cnt r=p.go(k);')
src=src.replace('for(int i=20;i<=31;i++)cout<<\' \'<<p.total[i];',"for(auto v:passed)cout<<' '<<v;")
src=src.replace('    cerr<<"seconds', '''    for(int i=1;i<=31;i++){cerr<<"size "<<i;for(int j=1;j<=31;j++)if(nov[0][i][j])cerr<<" "<<j<<":"<<nov[0][i][j];cerr<<endl;}
    cerr<<"seconds''')
Path('v4stats.cpp').write_text(src)
