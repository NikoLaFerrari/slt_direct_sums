from pathlib import Path
src=Path('portsieve.cpp').read_text()
i=src.index('Perm relabel');j=src.index('struct Step')
src=src[:i]+'''// Key for ordering the loops by cycle type. Inversion and relabeling
// preserve the lengths. The choice of order does not affect the result.
int typekey(Perm p){
 int key=0,done=0;
 for(int x=0;x<n0;x++)if(!(done>>x&1)){
  int k=0,i=x;
  do{k++;done|=1<<i;i=p[i];}while(i!=x);
  key+=(1<<(3*(k-1)));
 }
 return key;
}
'''.replace('n0','MAX')+src[j:]
src=src.replace('int root,rev;', 'int root,rev,type;')
src=src.replace('d.root=u;d.rev=v;','d.root=u;d.rev=v;d.type=typekey(p);')
src=src.replace('for(int i=0;i<a;i++)ports[i][0]=ports[i][1]=i;\n for(int i=0;i<b;i++){ports[a+i][0]=a+2*i;ports[a+i][1]=a+2*i+1;}','''for(int i=0;i<b;i++){ports[i][0]=2*i;ports[i][1]=2*i+1;}
 for(int i=0;i<a;i++)ports[i+b][0]=ports[i+b][1]=2*b+i;''')
src=src.replace('int n,m,pairs;', 'int n,m;')
src=src.replace('Sigs extend(const Sigs', Path('triple.inc').read_text()+'\nSigs extend(const Sigs')
src=src.replace(' long long tested=0,passed=0;', ''' long long tested=0,passed=0;
 vector<Tripmap> filters;
 if(!triples.empty()&&k>=3){
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)
   filters.emplace_back(i,j,k);
 }''')
src=src.replace('  for(const auto &a:ext){','''  int bound=0;
  for(int i=0;i<k;i++)if(ports[i][0]==ports[i][1])bound=max(bound,choices[i][s[i]].type);
  for(const auto &a:ext){''')
src=src.replace('   for(int l=0;l<length;l++){','''   bool ok=true;
   for(auto &t:filters)if(!t.set(z)){ok=false;break;}
   if(!ok)continue;
   for(int l=0;l<length;l++){''')
src=src.replace('     z[k]=v;c[k]=&choices[k][v];++tested;','''     if(choices[k][v].type<bound)continue;
     bool full=true;
     for(auto &t:filters)if(!t.contains(v)){full=false;break;}
     if(!full)continue;
     z[k]=v;c[k]=&choices[k][v];++tested;''')
src=src.replace(' for(int k=2;k<m;k++)q=extend(q,k);',''' for(int k=2;k<m;k++){
  q=extend(q,k);
  if(k==2&&b==0&&m>3)maketriples(q);
 }''')
src=src.replace(' if(argc!=4)return 1;', ' if(argc!=4)return 1;')
Path("portfast.cpp").write_text(src)
