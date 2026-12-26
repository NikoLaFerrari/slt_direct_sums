// Positive-triple assignment with parity completion.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <iomanip>
#include <random>
#include <set>
#include <fstream>
#include <vector>
#include <chrono>
using namespace std;
using u=uint64_t;
const int Q=4, M=5, E=M*M;
constexpr int sq=Q*Q;
constexpr int cub=Q*Q*Q;
constexpr u bit(int i){return u(1)<<i;}
struct Fitness{
 double val;
 int ok, used, ne;
 int before[5],after[5];
 void print(){
   cerr<<" score "<<fixed<<setprecision(4)<<val<<" free "<<ok<<" t/e "<<used<<"/"<<ne;
   for(int i=0;i<5;i++)cerr<<" "<<after[i]<<"/"<<before[i];
 }
};
mt19937 rng;
int randn(int n){return (uint64_t(rng())*n)>>32;}
int a,b,nn;int mode=0; double penalty=.15; u small=0,pairs=0,allpos=0; u corners[cub];int ids[cub];
u prmask[3][Q];int steps[]={sq,Q,1};int pos[3][cub];
using Config=array<u,cub>;
u extract(u p,int i){
 u r=0;
 while(p){int j=countr_zero(p);p&=p-1;r|=bit(pos[i][j]);}
 return r;
}
template<int ord>
u peelordinary(u mask){
 u t=mask;
 for(int i=3-ord;i<3;i++){
   auto s=steps[i];
   u v0=mask&prmask[i][0], v1=(mask>>s)&prmask[i][0],v2=(mask>>(2*s))&prmask[i][0],v3=(mask>>(3*s))&prmask[i][0];
   u v=((v0|v1)&(v2|v3))|(v0&v1)|(v2&v3);
   v|=v<<s;v|=v<<(2*s);
   t&=v;
 }
 return t;
}
inline void strip(u *t,int n,int s){
 u seen=0,twice=0;
 for(int k=0;k<n*s;k+=s){twice|=seen&t[k];seen|=t[k];}
 for(int k=0;k<n*s;k+=s)t[k]&=twice;
}
int countall(const u *x,int n){
 int ret=0;for(int i=0;i<n;i++)ret+=popcount(x[i]);return ret;
}
template<int ord>
void process(u *x,int m,int n,Fitness&h,int i){
 int N=m*n;
 int before=h.before[i]=countall(x,N),last=before;
 while(last){
  for(int j=0;j<m;j++)strip(x+j*n,n,1);
  if(m>1)for(int j=0;j<n;j++)strip(x+j,m,n);
  for(int j=0;j<N;j++)x[j]=peelordinary<ord>(x[j]);
  int r=countall(x,N);
  if(r==last)break;
  last=r;
 }
 h.after[i]=last;
 if(!last)h.ok++;
 else h.val+=0.7+double(last)/before;
}
Fitness score(const Config &v){
 Fitness h{};
 u layers[E]={};u g=0;int t=0;int odd=0;
 for(int j=0;j<nn;j++)if(v[j]){
  u u1=v[j];t++;g|=u1;
  for(u c=u1;c;c&=c-1)layers[countr_zero(c)]^=corners[j];
 }
 h.used=t;h.ne=popcount(g);
 if(!t){h.val=1000;return h;}
 // charge collisions between layers and positive tuples
 if(h.ne>t)h.val+=0.2*(h.ne-t);
 
 u reqA=0,reqB=0;
 for(int k=0;k<a*b;k++){
   u la=0,lb=0;
   for(int i=0;i<a;i++)if(i!=k/b)la|=layers[i*b+k%b];
   for(int i=0;i<b;i++)if(i!=k%b)lb|=layers[(k/b)*b+i];
   if(mode&2048)h.val+=penalty*popcount(layers[k]&~la&~lb);
   if(mode&4096)h.val+=penalty*popcount(layers[k]&~la&~lb&pairs);
   reqA|=layers[k]&~la;
   reqB|=layers[k]&~lb;
 }
 if(mode&1)h.val+=penalty*popcount(reqA&reqB&pairs);
 if(mode&512)h.val+=penalty*popcount(reqA|reqB);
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
 if(mode&32)for(int e=0;e<a*b;e++)h.val+=penalty*popcount(layers[e]&small);
 if(mode&64)h.val+=penalty*popcount((reqA|reqB)&small);
 if(mode&128)for(int e=0;e<a*b;e++)h.val+=penalty*int(bool(layers[e]&small));
 if(mode&16)h.val+=penalty*popcount(reqA&reqB);
 u pool[E]={},p[E]={};
 for(int s=0;s<a*b;s++){pool[s/b]|=layers[s];p[s%b]|=layers[s];}

 if(mode&2){for(int i=0;i<a;i++)pool[i]|=small;for(int i=0;i<b;i++)p[i]|=small;}
 if(mode&4){for(int i=0;i<a;i++)pool[i]|=1;for(int i=0;i<b;i++)p[i]|=1;}
 if(mode&8){for(int i=0;i<a;i++)pool[i]|=reqA&reqB&pairs;for(int i=0;i<b;i++)p[i]|=reqA&reqB&pairs;}
 process<3>(pool,1,a,h,0);process<3>(p,1,b,h,1);
 for(int i=0;i<3;i++){
  for(int s=0;s<a*b;s++)p[s]=extract(layers[s],i);
  process<2>(p,a,b,h,i+2);
 }
 return h;
}
vector<u> seeds;
bool isgraph(u p){
 for(int i=0;i<a;i++)if(popcount((p>>(i*b))&(bit(b)-1))==1)return false;
 u base=0;for(int i=0;i<a;i++)base|=bit(b*i);
 for(int i=0;i<b;i++)if(popcount(p&(base<<i))==1)return false;
 return true;
}
u pick(){
 u r=seeds[randn(seeds.size())];
 if(randn(10)<4)r|=seeds[randn(seeds.size())];
 if(randn(10)<3)for(int i=0;i<6;i++){
   auto s=r^bit(randn(a*b));if(isgraph(s)&&s)r=s;
 }
 return r;
}
void init(){
 for(int x=1;x<Q;x++)for(int y=1;y<Q;y++)for(int z=1;z<Q;z++){
  ids[nn]=100*x+10*y+z;
  for(int i:{0,x})for(int j:{0,y})for(int k:{0,z})corners[nn]|=bit(i*sq+j*Q+k);
  nn++;
 }
 for(int x=0;x<Q;x++)for(int y=0;y<Q;y++)for(int z=0;z<Q;z++){
  int s=x*sq+y*Q+z;
  int nz=(x!=0)+(y!=0)+(z!=0);
  (nz<2?small:nz==2?pairs:allpos)|=bit(s);
  prmask[0][x]|=bit(s);prmask[1][y]|=bit(s);prmask[2][z]|=bit(s);
  pos[0][s]=y*Q+z;pos[1][s]=x*Q+z;pos[2][s]=x*Q+y;
 }
 for(int i=0;i<a;i++)for(int j=i+1;j<a;j++)for(int k=0;k<b;k++)for(int l=k+1;l<b;l++)
  seeds.push_back(bit(i*b+k)|bit(i*b+l)|bit(j*b+k)|bit(j*b+l));
}
void dump(const Config&c,Fitness f,int k){
 cout<<"["<<a<<","<<b<<",[";bool first=1;
 for(int j=0;j<nn;j++)if(c[j]){
  if(!first)cout<<",";first=0;
  cout<<"["<<ids[j]<<","<<c[j]<<"]";
 }
 cout<<"]]"<<endl;
 cerr<<k;f.print();cerr<<"\n";
}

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

 int i=randn(nn),j=randn(nn);
 while(!v[i])i=randn(nn);
 int k=randn(100);
 if(k<15){swap(v[i],v[j]);return;}
 if(k<32){v[j]=pick();return;}
 if(k<41){v[i]=0;return;}
 if(k<47){v[j]=v[i];return;}
 if(k<55){v[i]=pick();return;}
 u r=v[i];
 for(int step=0;step<40;step++){
  int s=randn(a*b);
  u q=(k<88)?r^bit(s):r^bit(s)^bit(randn(a*b));
  if(isgraph(q)&&q&&q!=r){v[i]=q;return;}
 }
 v[i]=pick();
}
double soft(Fitness g,double t){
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
