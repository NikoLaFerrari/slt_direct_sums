from pathlib import Path
src=Path('strongseed.cpp').read_text()
s=src.replace('if(mode&16)',r'''if(mode&32)for(int e=0;e<a*b;e++)h.val+=penalty*popcount(layers[e]&small);
 if(mode&64)h.val+=penalty*popcount((reqA|reqB)&small);
 if(mode&128)for(int e=0;e<a*b;e++)h.val+=penalty*int(bool(layers[e]&small));
 if(mode&16)''')
s=s.replace('void mutate(Config &v){',r'''
vector<array<int,4>> quads;
vector<vector<int>> inc;
void init_quad(){
 // Four distinct triples forming an even set on individual coordinates.
 inc.resize(nn);
 for(int i=0;i<nn;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)for(int l=0;l<k;l++)
 if(!((corners[i]^corners[j]^corners[k]^corners[l])&small)){
  array<int,4> q{i,j,k,l};
  for(int s:q)inc[s].push_back(quads.size());
  quads.push_back(q);
 }
}
void quad(Config&v,int seed){
 int n=0;for(int j=0;j<nn;j++)if(v[j])n++;
 while(1){
  int i=randn(nn);if(!v[i]&&n)continue;
  for(int rep=0;rep<30;rep++){
   auto q=quads[inc[i][randn(inc[i].size())]];
   int k=randn(10);
   u a0=k==0||!n?pick():k<3?v[i]^pick():k<5?bit(randn(a*b)):k<8?v[i]:v[i]^v[q[randn(4)]];
   if(!a0)continue;
   bool ok=true;int freed=0;
   for(int t:q)if(!isgraph(v[t]^a0)){ok=false;break;}else freed+=int(v[t]==a0)-int(!v[t]);
   if(ok&&freed<n){
    for(int t:q)v[t]^=a0;
    return;
   }
  }
  return;
 }
}
void mutate(Config &v){
 if((mode&256)||randn(100)<40){quad(v,0);return;}
''')
s=s.replace('init();mode=','init();init_quad();mode=')
s=s.replace('int t=min(nn,a*b+randn(5));for(int j=0;j<t;j++)v[j]=pick();\n    shuffle(v.begin(),v.begin()+nn,rng);','''if(mode&256){for(int k=0;k<6;k++)quad(v,1);}else{
    int t=min(nn,a*b+randn(5));for(int j=0;j<t;j++)v[j]=pick();
    shuffle(v.begin(),v.begin()+nn,rng);}''')
s=s.replace('.16*exp(-5.0*k/rounds)', '.21*exp(-4.3*k/rounds)')
Path('quadseed.cpp').write_text(s)
