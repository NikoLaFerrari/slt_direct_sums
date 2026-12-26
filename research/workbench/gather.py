from pathlib import Path
src=Path('quadseed.cpp').read_text()
s=src.replace('#include <random>','#include <random>\n#include <set>\n#include <fstream>')
s=s.replace('if(mode&32)',r'''if(mode&512)h.val+=penalty*popcount(reqA|reqB);
 if(mode&1024){
   int dc[3][4]={};
   for(u v=(reqA|reqB)&pairs;v;v&=v-1){
    int i=countr_zero(v);
    int val[3]={i/16,i/4%4,i%4};
    int j=0;while(val[j])++j;
    for(int k=0;k<3;k++)if(k!=j)dc[k][val[k]]|=1<<j;
   }
   for(auto&w:dc)for(int c:w)if(popcount(unsigned(c))>1)h.val+=penalty;
 }
 if(mode&32)''')
i=s.index('int main(')
s=s[:i]+r'''double soft(Fitness g,double t){
 double u0=0;
 for(int k=0;k<5;k++)if(g.after[k])u0+=.10+double(g.after[k])/g.before[k];
 return t*u0+(g.val-u0-.6*(5-g.ok));
}
int main(int argc,char**argv){
 a=atoi(argv[1]);b=atoi(argv[2]);rng.seed(atoi(argv[3]));int reps=atoi(argv[4]),rounds=atoi(argv[5]);init();init_quad();mode=atoi(argv[6]);penalty=atof(argv[7]);
 set<Config> pool; vector<Config> bank;
 double best=1e6;
 int id;u mask;Config bc{};
 while(cin>>id>>mask)for(int j=0;j<nn;j++)if(ids[j]==id)bc[j]=mask;
 if(bc!=Config{})bank.push_back(bc);
 for(int i=0;i<reps;i++){
   Config v{};
   if(bank.size()&&i%7)v=i%4==0?bc:bank[randn(bank.size())];
   else{
    int t=min(nn,a*b+randn(5));for(int j=0;j<t;j++)v[j]=pick();
    shuffle(v.begin(),v.begin()+nn,rng);
   }
   Fitness f=score(v);
   double cap=.01+.18*randn(100)/100;
   double scale=.6+.7*randn(100)/100;
   for(int k=0;k<rounds;k++){
    Config w=v;mutate(w);
    if(randn(10)==0&&w!=Config{})mutate(w);
    Fitness g=score(w);
    if(g.ok==5&&g.used&&pool.insert(w).second){
      bank.push_back(w);if(g.val<best){best=g.val;bc=w;}
      dump(w,g,i*rounds+k);
      if(g.val<.00001)return 0;
    }
    double temp=cap*exp(-4.2*k/rounds);
    double q=soft(f,scale)-soft(g,scale);
    if(q>=0||double(rng())/4294967296.<exp(q/temp)){v=w;f=g;}
   }
   if(pool.size()>=9000)break;
 }
 return 0;
}
'''
Path('gather.cpp').write_text(s)
