from pathlib import Path
src=Path('qgen2.cpp').read_text()
src=src.replace('bool ok=true;int comps[16],nc=0;', 'bool ok=true;int comps[16],nc=0,closures[16],extra=0;')
src=src.replace('comps[nc++]=C;', 'closures[nc]=H;comps[nc++]=C;')
src=src.replace('if(ok){\n                int U','''if(ok){
                int group[16];int count=0;
                for(int l=0;l<nc;l++){
                    int tmp=closures[l];
                    for(int i=0;i<count;)if(group[i]&tmp)tmp|=group[i],group[i]=group[--count];else i++;
                    group[count++]=tmp;
                }
                for(int l=0;l<count;l++){
                    int v=group[l];
                    if(!qrank[v])qrank[v]=rank2[v]&&ok3(v,miss)?1:-1;
                    if(qrank[v]<0){extra=1;break;}
                    for(int k=0;k<l;k++)for(int i=0;i<4;i++){
                        int D=flip4[i][group[k]]&v;
                        if(pc[D]<4)continue;
                        for(int j=0;j<4;j++)if(j!=i)for(int w=0;w<2;w++){
                            int mask=0;
                            for(int x=0;x<16;x++)if((x>>i&1)==w)mask|=1<<x;
                            int B=(D|flip4[j][D])&mask;
                            if(pc[B]==8)extra=1;
                        }
                    }
                }
                int U''')
src=src.replace('(short)pc[Q],0,0});','(short)pc[Q],(short)extra,0});')
Path('qgen3.cpp').write_text(src)
src=Path('exlab5.py').read_text().replace('qgenout2.txt','qgenout3.txt').replace(" d=prep()", " d=prep('qgenout3.txt')").replace('    put(cg(zz,1),L', '    put(bgt,E0*(z==zz))\n    put(cg(zz,1),L').replace("data[i,:11]","data[i,:12]")
Path('exlab6.py').write_text(src)
src=Path('exgen2.py').read_text().replace("def prep():","def prep(fn='qgenout2.txt'):").replace("np.loadtxt('qgenout2.txt',dtype","np.loadtxt(fn,dtype")
Path('exgen2.py').write_text(src)

