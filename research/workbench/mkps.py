from pathlib import Path
src=Path('portmatch.cpp').read_text()
i=src.index('struct Step')
j=src.index('int n,m,pairs')
src=src[:i]+'''struct Step{
 Perm p;
 int root,rev;
 int y[M],src[35],tgt[35],foot[35];
 int Nf;
};
''' +src[j:]
src=src.replace('vector<Perm> aut,fix[5];','')
i=src.index('int cyclecode(');j=src.index('void setup()')
src=src[:i]+'''
// Store only the first n-1 images, since the last is determined.
int code(Perm p){
 int h=0;
 for(int i=0;i<n-1;i++)h=h*8+p[i];
 return h;
}
vector<int> pid[5];
int ident(int j,Perm p){
 int t=pid[j][code(p)];
 assert(t!=-1);return t;
}
''' +src[j:]
src=src.replace('void setup()', 'void setup(int a,int b)')
i=src.index(' m=5-pairs;');j=src.index(' Perm p=id;',i)
src=src[:i]+'''
 m=a+b;
 for(int i=0;i<a;i++)ports[i][0]=ports[i][1]=i;
 for(int i=0;i<b;i++){ports[a+i][0]=a+2*i;ports[a+i][1]=a+2*i+1;}
 for(int j=0;j<m;j++)pid[j].resize(1<<(3*(n-1)),-1);
''' +src[j:]
i=src.index('d.type=cyclecode(');j=src.index('   for(int k=0;k<subsets.size();k++){',i)
src=src[:i]+'''
   pid[j][code(p)]=int(choices[j].size());
   if(u==v)pid[j][code(r)]=int(choices[j].size());
''' +src[j:]
src=src[:src.index('long long tested=')]
Path("portsieve.cpp").write_text(src+Path("sieve.inc").read_text())
