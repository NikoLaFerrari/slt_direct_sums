from pathlib import Path
src=Path('qgen.cpp').read_text()
src=src.replace('bool ok=true;', 'bool ok=true;int comps[16],nc=0;')
src=src.replace('todo^=C;', '''todo^=C;
                for(int l=0;l<nc;l++)for(int i=0;i<4;i++){
                    int D=flip4[i][comps[l]]&C;
                    if(pc[D]<4)continue;
                    for(int j=0;j<4;j++)if(j!=i){
                        int B=D|flip4[j][D];
                        if(((int)flip4[i][B]|B)==65535)ok=false;
                    }
                }
                if(!ok)break;
                comps[nc++]=C;''')
Path('qgen2.cpp').write_text(src)
src=Path('exlab.py').read_text().replace('groups=sorted(set(tuple(map(int,line.split()[:5]))','groups=sorted(set(tuple(map(int,line.split()[:4]+[line.split()[5],line.split()[7]]))')
src=src[:src.index(' for z,n,i,q,tags')] +''' for z,n,i,q,tags,zh in groups:
    k=(z,n,i,tags,zh);best[k]=max(q,best.get(k,-1))
 g=[(z,n,i,q,t,zt,x('hh',z,n,i,t,zt)) for (z,n,i,t,zt),q in best.items()]
''' + src[src.index(' def sumg'):]
src=src.replace("    if l:le(sumg",'''    le(sumg(z,5),z*m0,'x capz1',z)
    le(sumg(z,4)-sumg(z,5),(4-z)*m0,'x capz2',z)
    if l:le(sumg''')
src=src.replace('from exgen import *','from exgen2 import *')
Path('exlab3.py').write_text(src)
for f,ff in [('exgen.py','exgen2.py'),('exlab2.py','exlab4.py')]:
 src=Path(f).read_text().replace('qgenout.txt','qgenout2.txt').replace('from exlab import','from exlab3 import')
 Path(ff).write_text(src)

