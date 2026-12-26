from pathlib import Path
src=Path('v4probe.cpp').read_text().replace('struct Pair{','''ofstream ds("v4pass.dat",ios::binary);
void putdata(int m,int b,int k){
    unsigned char buf[64];int t=0;
    buf[t++]=m;buf[t++]=b;buf[t++]=k;buf[t++]=bl.n;
    for(int i=0;i<bl.n;i++)buf[t++]=(bl.Z[i]*b+bl.Y[i])*m+bl.X[i];
    ds.write((char*)buf,t);
}
struct Pair{''')
src=src.replace('passed[4]++;','passed[4]++;putdata(m,n,k);')
# positions with m=n=k=7 no survivor, still avoid byte overflow.
src=src.replace('unsigned char buf[64]','unsigned short buf[64]').replace('ds.write((char*)buf,t);','ds.write((char*)buf,t*2);')
src=src.replace('fill(&slices[0][0],&slices[0][0]+21,0);','for(auto &a:slices)fill(a,a+7,0);').replace('fill(&match[0][0],&match[0][0]+21,0);','for(auto &a:match)fill(a,a+7,0);')
Path('v4file.cpp').write_text(src)

