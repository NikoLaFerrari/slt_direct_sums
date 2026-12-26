from pathlib import Path
src=Path('qgen4.cpp').read_text()
src=src[:src.index('                int group[16]')] +src[src.index('                int maxE='):]
src=src[:src.index('                    if(v>trials)')]+src[src.index('                    if(!Q&&!Z)'):]
src=src.replace('using key=array<short,14>;', 'int mode;\nusing key=array<short,14>;').replace('int main(){','int main(int argc,char **argv){mode=atoi(argv[1]);')
src=src.replace('=rank2[C]&&ok3(C,miss)?','=rank2[C]&&((mode&1)||ok3(C,miss))?')
src=src.replace('=rank2[H]&&ok3(H,miss)?','=(mode&8)||(rank2[H]&&((mode&2)||ok3(H,miss)))?')
src=src.replace('for(int l=0;l<nc;l++)for','if(!(mode&4))for(int l=0;l<nc;l++)for')
src=src.replace('fill(bestAll,bestAll+65536,0);fill(okayL,okayL+65536,0);','if(!(mode&1)){fill(bestAll,bestAll+65536,0);fill(okayL,okayL+65536,0);}')
src=src.replace('if(four.check(V,A,miss))','if(four.check(V,A,miss))')
Path('qrel.cpp').write_text(src)

