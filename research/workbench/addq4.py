from pathlib import Path
src=Path('qgen3.cpp').read_text()
src=src.replace('using key=array<short,13>;', '''using key=array<short,14>;
int bestAll[65536],mono[65536],okayL[65536];
int evalMax(int W,m *miss) {
    if(!W)return 0;
    if(bestAll[W])return bestAll[W]-1;
    int a=W&-W,y=W^a,val=0;
    for(int z=y;;z=(z-1)&y) {
        int C=z|a;
        if(!okayL[C])okayL[C]=rank2[C]&&ok3(C,miss)?1:-1;
        if(okayL[C]>0)val=max(val,ec[C]+evalMax(y^z,miss));
        if(val==ec[W]||!z)break;
    }
    bestAll[W]=val+1;
    return val;
}''').replace('int qrank[65536]={};','fill(bestAll,bestAll+65536,0);fill(okayL,okayL+65536,0); int qrank[65536]={};')
src=src.replace('int U=4*pc[V]-2*ec[V],UU=0,J=0;', '''int maxE=evalMax(L,miss);
                int loss=ec[L]-maxE;
                int U=4*pc[V]-2*ec[V],UU=0,J=0;''')
src=src.replace('int Up=U;', 'int Up=U;')
src=src.replace('int v=12','Up=max(Up,U+loss);int v=12')
src=src.replace('(short)pc[Q],(short)extra,0});','(short)pc[Q],(short)extra,(short)loss,(short)maxE});')
Path('qgen4.cpp').write_text(src)
src=Path('exlab6.py').read_text().replace('qgenout3.txt','qgenout4.txt').replace('E0,_=data.T','E0,loss,maxE=data.T').replace('    put(bgt,E0','''    put(cg(zz,2)-4*cg(zz,1), (maxE-4*L)*(z==zz)*(-1)) if False else None
    put(-cg(zz,2)+4*cg(zz,1), (4*L-maxE)*(z==zz))
    put(-cg(zz,2),(loss-ip)*(z==zz))
    put(4*sumg(zz,1)-2*sumg(zz,2)+4*bgt,(4*n-2*ip+UU+2*loss)*(z==zz))
    put(bgt,E0''').replace(" if 'h'in mode:",''' put(r['UU'](3)+4*sum(r['col']['B'](zz) for zz in range(5)),UU+loss)
 put(r['U'](3)+4*sum(r['col']['B'](zz) for zz in range(5)),U+UU+loss)
 if 'h'in mode:''').replace("data[i,:12]","data[i,:]")
Path('exlab7.py').write_text(src)
src=Path('exgen2.py').read_text().replace('E0,_=data.T','E0,*_=data.T')
Path('exgen2.py').write_text(src)

