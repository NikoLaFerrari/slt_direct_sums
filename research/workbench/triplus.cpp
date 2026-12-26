#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <iostream>
#include <random>
#include <iomanip>
using namespace std;
using u=uint64_t;
using z=uint32_t;
constexpr int m=27;
u bit(int i){return u(1)<<i;}
struct Config{array<z,m> g;};
int ids[m],cor[m][8];
u C[m];u pm[3],base[]={0,0,0};
int T[3][m],P[3][m];
vector<z> seed;
mt19937 gen;
int rnd(int n){return u(gen())*n>>32;}
z U[3];
inline z keep(z v,int i){
 int h=i==0?9:i==1?3:1;
 z f=v&U[i],g=(v>>h)&U[i],k=(v>>(2*h))&U[i];
 z r=(f&g)|((f|g)&k);
 return v&(r|(r<<h)|(r<<(2*h)));
}
bool valid(z v){
 z a=keep(v,0),b=keep(v,1),c=keep(v,2);
 return ((a&b)|((a|b)&c))==v;
}
void init(){
 int n=0;
 for(int j=0;j<m;j++){T[0][j]=j/9;T[1][j]=j/3%3;T[2][j]=j%3;}
 for(int i=1;i<=3;i++)for(int j=1;j<=3;j++)for(int k=1;k<=3;k++){
  int w=0;ids[n]=100*i+10*j+k;
  for(int x:{0,i})for(int y:{0,j})for(int h:{0,k}){
   cor[n][w++]=16*x+4*y+h;
   C[n]|=bit(16*x+4*y+h);
  }
  n++;
 }
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++){
  int w=i*9+j*3+k;
  T[0][w]=i;T[1][w]=j;T[2][w]=k;
  P[0][w]=j*3+k;P[1][w]=i*3+k;P[2][w]=i*3+j;
  for(int d=0;d<3;d++)if(!T[d][w])U[d]|=1u<<w;
  for(int d=0;d<3;d++){
   z a=0;
   for(int t=0;t<m;t++)if(T[d][w]==T[d][t]&&T[(d+1)%3][w]!=T[(d+1)%3][t]&&T[(d+2)%3][w]!=T[(d+2)%3][t])a|=1u<<t;
   seed.push_back(a);
  }
 }
 for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int h=0;h<4;h++){
  int q=16*x+4*y+h;
  if(!x)pm[0]|=bit(q);if(!y)pm[1]|=bit(q);if(!h)pm[2]|=bit(q);
 }
}
template<int ord>
u keepord(u mask){
 u t=mask;
 for(int i=3-ord;i<3;i++){
   auto s=i==0?16:i==1?4:1;
   u a=mask&pm[i],b=(mask>>s)&pm[i],c=(mask>>(2*s))&pm[i],d=(mask>>(3*s))&pm[i];
   u v=((a|b)&(c|d))|(a&b)|(c&d);
   v|=v<<s;v|=v<<(2*s);
   t&=v;
 }
 return t;
}
inline u pairproj(u x,int i){
 if(i==0){x|=x>>32;x|=x>>16;return x&65535;}
 if(i==1){x|=x>>8;x|=x>>4;x&=pm[1];}
 else{x|=x>>1;x|=x>>2;x&=pm[2];x=(x*0x249ull>>9)&0x000f000f000f000full;}
 return (x|(x>>12)|(x>>24)|(x>>36))&65535;
}
inline u colproj(u x,int i){
 if(i==0){x|=x>>8;x|=x>>4;x|=x>>2;x|=x>>1;x&=pm[1]&pm[2];return (x|(x>>15)|(x>>30)|(x>>45))&15;}
 if(i==1){x|=x>>32;x|=x>>16;x|=x>>2;x|=x>>1;return ((x&0x1111ull)*0x249ull>>9)&15;}
 x|=x>>32;x|=x>>16;x|=x>>8;x|=x>>4;return x&15;
}
struct Fitness{
 double score=0,pen=0,core=0;
 int bad=0,broken=0,words=0,npos=0,ne=0;
 int before[15]={},after[15]={};
};
template<int s>
void eval4(u *x,Fitness&h,int i){
 constexpr int nt=s==1?3:s==2?9:27;
 int last=0;
 for(int k=0;k<nt;k++)last+=popcount(x[k]);h.before[i]=last;
 while(last){
  for(int j=1;j<nt;j*=3){
   for(int b=0;b<nt;b+=3*j)for(int k=b;k<b+j;k++){
    u a=x[k],b0=x[k+j],c=x[k+2*j];u twice=(a&b0)|((a|b0)&c);
    x[k]&=twice;x[k+j]&=twice;x[k+2*j]&=twice;
   }
  }
  int n=0;for(int k=0;k<nt;k++){x[k]=keepord<4-s>(x[k]);n+=popcount(x[k]);}
  if(n==last)break;last=n;
 }
 if(last){
  h.broken++;h.core+=.15+double(last)/h.before[i];
 }
 h.after[i]=last;
}
double ratio;
Fitness score(const Config&c){
 Fitness h;u L[m]={};z tg[64]={},active=0;
 for(int i=0;i<m;i++)if(z v=c.g[i]){
  h.npos++;active|=v;
  for(z t=v;t;t&=t-1)L[countr_zero(t)]^=C[i];
  for(int r:cor[i])tg[r]^=v;
 }
 if(!active){h.score=10000;return h;}
 h.ne=popcount(active);
 for(z v:tg)if(v){
  z a=keep(v,0),b=keep(v,1),d=keep(v,2);
  h.bad+=popcount(v^((a&b)|((a|b)&d)))+popcount(v^(a|b|d));
  h.words+=popcount(v);
 }
 u tb[m];
 for(int i=0;i<3;i++){
  fill(tb,tb+3,0);
  for(int k=0;k<m;k++)tb[T[i][k]]|=L[k];
  eval4<1>(tb,h,i);
  for(int j=0;j<3;j++){
   fill(tb,tb+9,0);
   for(int k=0;k<m;k++)tb[P[j][k]]|=pairproj(L[k],i);
   eval4<2>(tb,h,3+3*i+j);
  }
  for(int k=0;k<m;k++)tb[k]=colproj(L[k],i);
  eval4<3>(tb,h,12+i);
 }
 h.pen=ratio*h.bad+0.20*max(0,h.ne-h.npos);
 for(int j=0;j<3;j++){
   int u=0;
   for(int k=0;k<m;k++)if(L[k])u|=1<<T[j][k];
   if(u!=7)h.pen+=3.0;
 }
 if(h.ne<10)h.pen+=0.35*(10-h.ne);
 
 h.score=h.core+h.pen;
 return h;
}
z box(){return seed[rnd(seed.size())];}
z change(z a){
 if(!a)return box();
 for(int k=0;k<18;k++){
  z y=a^(1u<<rnd(m));
  if(rnd(2))y^=1u<<rnd(m);
  if(valid(y)&&y!=a)return y;
 }
 return box()|a;
}
void mod(Config&c){
 int i=rnd(m),j=rnd(m);
 while(!c.g[i])i=rnd(m);
 z a=c.g[i],b=c.g[j];int l=rnd(100);
 if(l<10)swap(c.g[i],c.g[j]);
 else if(l<16)c.g[i]=0;
 else if(l<26)c.g[j]=box();
 else if(l<46)c.g[j]=a;
 else if(l<60)c.g[j]=change(a);
 else if(l<73){z y=a|box();c.g[i]=y;}
 else if(l<79){z v=a&~box();if(valid(v))c.g[i]=v;}
 else if(l<92)c.g[i]=change(a);
 else{
  // mutate all copies of a support, preserving correlations
  if(!b)b=box();
  for(z&v:c.g)if(v==a&&rnd(4))v=b;
 }
}
void out(Config c,Fitness h,int i){
 cerr<<i<<" "<<h.score<<" broken "<<h.broken<<" bad "<<h.bad<<" n "<<h.words<<" t/e "<<h.npos<<"/"<<h.ne;
 for(int j=0;j<15;j++)if(h.after[j])cerr<<" "<<j<<":"<<h.after[j]<<"/"<<h.before[j];
 cerr<<endl;cout<<"[";
 bool start=1;
 for(int j=0;j<m;j++)if(c.g[j]){
  if(!start)cout<<",";start=false;cout<<"["<<ids[j]<<","<<c.g[j]<<"]";
 }
 cout<<"]"<<endl;
}
int main(int argc,char**argv){
 init();for(auto r:seed)assert(valid(r));
 for(int i=0;i<64;i++){
  int a=i/16,b=i/4%4,c=i%4;
  assert(pairproj(bit(i),0)==bit(4*b+c));
  assert(pairproj(bit(i),1)==bit(4*a+c));
  assert(pairproj(bit(i),2)==bit(4*a+b));
  assert(colproj(bit(i),0)==bit(a));
  assert(colproj(bit(i),1)==bit(b));
  assert(colproj(bit(i),2)==bit(c));
 }
 gen.seed(atoi(argv[1]));int reps=atoi(argv[2]),rounds=atoi(argv[3]);ratio=atof(argv[4]);
 Fitness best;best.score=1e7;Config bc{};
 for(int i=0;i<reps;i++){
  Config v{};
  if(i%4==3)v=bc;else {
   for(int j=0;j<13;j++)v.g[j]=box();
   shuffle(v.g.begin(),v.g.end(),gen);
  }
  Fitness f=score(v);
  for(int k=0;k<rounds;k++){
   Config w=v;mod(w);
   Fitness g=score(w);
   if(g.score<best.score){best=g;bc=w;out(w,g,i*rounds+k);}
   if(g.score<1e-8)return 0;
   double temp=.195*exp(-5.3*k/rounds);
   if(g.score<=f.score||double(gen())/4294967296.<exp((f.score-g.score)/temp)){v=w;f=g;}
  }
 }
}
