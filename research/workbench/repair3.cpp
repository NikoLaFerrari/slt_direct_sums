// Five inputs ordered x,y,a,b,z, widths at most 4. Search by editing rows
// and repairing lost moves. Modes 0=three tags, 1=two switches, 2=3 support.
#include <array>
#include <bit>
#include <cstdint>
#include <cassert>
#include <cmath>
#include <algorithm>
#include <random>
#include <vector>
#include <iostream>
using namespace std;
using u=uint64_t;
using State=array<u,16>;
using Four=array<u,4>;
constexpr u bit(int i){return u(1)<<i;}
mt19937 rng;
int randn(int n){return (uint64_t(rng())*n)>>32;}
int sizeOf(const State&t){int N=0;for(auto v:t)N+=popcount(v);return N;}
int wid[5],stepA[5]={256,64,16,4,1},mode;
int proj[5][1024],backM[5][256],first[5][1024],acts[1024];
u fac[3][4];int cs[3][64];
State can,need[5];int px[3][64];
bool test(const State&t,int k){return (t[k/64]>>(k&63))&1;}
void put(State&t,int k){t[k/64]|=bit(k&63);}
void drop(State&t,int k){t[k/64]&=~bit(k&63);}
void init(){
 for(int i=0;i<64;i++)for(int j=0;j<3;j++){
  int s=stepA[j+2];fac[j][i/s%4]|=bit(i);
  px[j][i]=(i/4/s)*s+i%s;
 }
 for(int z=0;z<1024;z++){
  bool allow=true;
  for(int j=0;j<5;j++){
    int d=stepA[j],q=z/d%4,h=proj[j][z]=(z/d/4)*d+z%d;
    first[j][z]=z-q*d;backM[j][h]=z-q*d;
    allow&=q<wid[j];
  }
  if(!allow)continue;
  put(can,z);
  int x=z/256,y=z/64%4,c=z%4;
  int req=mode==0?(x&&y?31:3):
       mode==1?(19+(x?4:0)+(y?8:0)):
       mode==2?(19+(x&&y&&c?12:0)):
       mode==3?(19+(x&&y?12:0)):
       mode==4?(3+(x?4:0)+(y?8:0)+(x&&y?16:0)):
       mode==5?(19+(x&&c?4:0)+(y&&c?8:0)):
       mode==6?(19+((x||c)?4:0)+(y?8:0)):31;
  acts[z]=req;
  for(int i=0;i<5;i++)if(req>>i&1)put(need[i],z);
 }
}
inline u good(u x,int j){
 int d=stepA[j+2];u mask=fac[j][0];
 u a=x&mask,b=(x>>d)&mask,c=(x>>(2*d))&mask,e=(x>>(3*d))&mask;
 u v=(a&b)|(c&e)|((a|b)&(c|e));
 v|=v<<d;v|=v<<(2*d);
 return v;
}
inline u multi(u a,u b,u c,u d){return (a&b)|(c&d)|((a|b)&(c|d));}
inline u twice(const u*p,int d){return multi(*p,p[d],p[2*d],p[3*d]);}
int badlist[6000];
int bad(const State&t){
 int n=0;
 for(int k=0;k<16;k++){
  u v=t[k];if(!v)continue;
  for(int i=0;i<5;i++){
    u y=v&need[i][k];if(!y)continue;
    int d=i?1:4;
    u m=i<2?twice(t.data()+k-(k/d%4)*d,d):good(v,i-2);
    u x=y&~m;
    while(x){int h=countr_zero(x);x&=x-1;badlist[n++]=5*(64*k+h)+i;}
  }
 }
 return n;
}
int select(const State&t){
 int id=randn(sizeOf(t));
 for(int k=0;k<16;k++){
  u x=t[k];int c=popcount(x);
  if(id>=c){id-=c;continue;}
  while(id--)x&=x-1;return 64*k+countr_zero(x);
 }
 return -1;
}
struct Fitness{
 double val;
 int N,nBad,ok,pre[5],post[5];
 Four cores[5];
};
void judge(Four q,Fitness&h,int i){
 int n=0;for(auto v:q)n+=popcount(v);
 h.pre[i]=n;int count=n,remaining=0,iter=0;int width=0;
 while(count){
   u t=twice(q.data(),1);int now=0;
   for(auto &x:q){
     x&=t;
     if(!x)continue;
     for(int d=0;d<3;d++)x&=good(x,d);
     now+=popcount(x);
   }
   if(!iter)width=count-now;
   iter++;
   if(count==now)break;
   count=now;remaining+=now;
 }
 h.post[i]=count;h.cores[i]=q;
 if(!count)h.ok++;
 else h.val+=.13+double(count)*.0035+.60*count/(n+.01)+.015/(width+1);
}

using Masks=array<array<Four,4>,5>;
Masks mk[5120];
bool allowed[5120];
void prep(){
 for(int e=0;e<5120;e++){
   int w=e/5,j=e%5;
   if(!test(can,w))continue;
   if(j<2&&w/stepA[j]%4==0)continue;
   allowed[e]=true;
   // At positions except j, keep the label of w fixed.
   // At ordinary positions additionally keep zero fixed.
   for(int i=0;i<5;i++){
     if(i!=j){
       // Missing i. Assign a toggle only at j.
       int q=proj[i][w],k=j-(i<j);int d=stepA[k+1];
       for(int r=0;r<4;r++){
        int p=q-q/d%4*d+r*d;if(j<2&&!r)continue;
        int other=1-j; // when j is a tag, both zeros may matter
        int u[4]={p,p,p,p};
        if(j!=0&&i!=0)u[1]=u[3]=p%64;
        if(j!=1&&i!=1){
          int d0=i?16:64;
          for(int l=2;l<4;l++)u[l]-=(u[l]/d0%4)*d0;
        }
        for(int z:u)mk[e][i][k][z/64]|=bit(z%64);
       }
     }
     else {
       // Missing j. All 4 labels except one must be fixed.
       for(int p=0;p<256;p++){
        int free=-1;
        for(int v=0;v<4;v++){
          int t=v+(v>=i),q=stepA[v+1],x=p/q%4;
          if(x==w/stepA[t]%4||(t<2&&x==0))continue;
          if(free!=-1){free=-2;break;}
          free=v;
        }
        if(free>=0)mk[e][i][free][p/64]|=bit(p%64);
       }
     }
   }
 }
}
bool empty(Four p,const array<Four,4>&M){
 for(;;){
   u y=twice(p.data(),1);bool go=false,live=false;
   for(int z=0;z<4;z++){
     u x=p[z]&(y|M[0][z]);
     if(x)for(int j=0;j<3;j++)x&=good(x,j)|M[j+1][z];
     live|=x!=0;
     if(p[z]!=x){go=true;p[z]=x;}
   }
   if(!go)return !live;
 }
}
int blocked[5500];
int assign(const Four* p,int n,const Fitness& h){
 Masks masks{};
 int ans=n;
 for(int k=0;k<n;k++){
   blocked[k]=1;int e=badlist[k];if(!allowed[e])continue;
   Masks v=masks;
   bool ok=true;
   for(int i=0;i<5;i++)if(!h.post[i]){
     for(int d=0;d<4;d++)for(int x=0;x<4;x++)v[i][d][x]|=mk[e][i][d][x];
     if(!empty(p[i],v[i])){ok=false;break;}
   }
   if(ok){masks=v;ans--;blocked[k]=0;}
 }
 return ans;
}

Fitness score(const State&t){
 Four all[5];
 Fitness h{};
 int n=h.N=sizeOf(t);
 if(!n){h.val=1e6;return h;}
 h.nBad=bad(t);
 h.val=.116*h.nBad+max(0,85-n)*.091+max(0,n-255)*.002;
 Four p{},q{};
 for(int i=0;i<16;i++){p[i/4]|=t[i];q[i%4]|=t[i];}
 all[1]=p;all[0]=q;judge(p,h,1);judge(q,h,0);
 for(int j=0;j<3;j++){
  p={};
  for(int k=0;k<16;k++){
    u x=t[k];int base=k%4*16;
    while(x){int c=countr_zero(x);x&=x-1;p[k/4]|=bit(base+px[j][c]);}
  }
  all[j+2]=p;judge(p,h,j+2);
 }
 if(h.nBad<=25&&h.ok>=3) {
     int k=assign(all,h.nBad,h);
     h.val-=(h.nBad-k)*.099;
     h.nBad=k;
 }
 return h;
}
bool fix(State &v,int bias,int lim){
 for(int c=0;c<lim;c++){
  int n=bad(v);if(!n)return sizeOf(v)>0;
  int e=badlist[randn(n)],k=e/5,j=e%5;
  if(randn(100)<bias){drop(v,k);continue;}
  int d=stepA[j],best=10000,l=-1;
  int mult=randn(3)?6:1;
  for(int z=first[j][k],end=z+wid[j]*d;z<end;z+=d)if(z!=k){
    put(v,z);
    int cost=0;
    for(int s=0;s<5;s++)if((acts[z]>>s&1)&&s!=j){
      int a=first[s][z],b=stepA[s];bool pass=false;
      for(int p=a;p<a+b*wid[s];p+=b)if(p!=z&&test(v,p)){pass=true;break;}
      if(!pass)cost++;
    }
    drop(v,z);
    cost=cost*mult+randn(8);
    if(cost<best){best=cost;l=z;}
  }
  put(v,l);
 }
 return sizeOf(v)>0;
}
int forcedDel(const State&t,const Fitness&f,int* out){
 int i=randn(5),cnt=0;
 for(;!f.post[i];)i=(i+1)%5;
 int d=stepA[i],s=randn(f.post[i]),k=0;
 while(s>=popcount(f.cores[i][k])){s-=popcount(f.cores[i][k]);k++;}
 u x=f.cores[i][k];while(s--)x&=x-1;
 int a=backM[i][k*64+countr_zero(x)];
 for(int j=a;j<a+4*d;j+=d)if(test(t,j))out[cnt++]=j;
 return cnt;
}
void mutate(State&v,const Fitness&f){
 int p=randn(100),bias=0;
 if(p<30&&f.ok<5){
  int arr[4];int m=forcedDel(v,f,arr);
  for(int j=0;j<m;j++)drop(v,arr[j]);
  bias=35+randn(60);
 }else if(p<54){
  int a=select(v);drop(v,a);bias=20+randn(80);
 }else if(p<83){
  int a=select(v);
  int n=1+randn(2);
  while(n--){
   int k=randn(5);a=first[k][a]+stepA[k]*randn(wid[k]);
  }
  put(v,a);bias=randn(38);
 }else if(p<90){
  int a=select(v),k=randn(5);drop(v,a);
  put(v,first[k][a]+stepA[k]*randn(wid[k]));
  bias=randn(65);
 }else{
   if(!f.nBad&&randn(3)==0){
    int a=select(v);
    int mask=acts[a];int b=a;
    for(int j=0;j<5;j++)if(mask>>j&1){
      int x=b/stepA[j]%4;int y=randn(wid[j]-1);if(y>=x)y++;
      int r=stepA[j]*(y-x);
      if(r>0)for(int z=1023-r;z>=0;--z) {if(z/stepA[j]%4==x&&test(v,z)&&randn(7)==0)put(v,z+r);}
    }
   }
   bias=randn(84);
 }
 int lim=randn(4)?20+randn(60):randn(6);
 fix(v,bias,lim);
}
void dump(const State& w,const Fitness& g,int rep,int k){
 cout<<"[4,4,[";for(int z=0;z<16;z++){if(z)cout<<",";cout<<w[z];}cout<<"]]"<<endl;
 cerr<<rep<<"."<<k<<" val "<<g.val<<" N "<<g.N<<" bad "<<g.nBad<<" ok "<<g.ok;
 for(int i=0;i<5;i++)cerr<<" "<<g.post[i]<<"/"<<g.pre[i];cerr<<"\n";
}
State initial(){
 State v=can;
 for(int i=0;i<670;i++){
    State w=v;
    int z=select(v);drop(w,z);
    if(fix(w,100,650)&&sizeOf(w)>100)v=w;
 }
 return v;
}
int main(int argc,char**argv){
 mode=atoi(argv[1]);for(int i=0;i<5;i++)wid[i]=argv[2][i]-48;
 rng.seed(atoi(argv[3]));int reps=atoi(argv[4]),rounds=atoi(argv[5]);init();prep();
 State start{};
 if(argc>6)for(auto &v:start)cin>>v;
 State best{}; Fitness bf{};bf.val=1e5;
 for(int r=0;r<reps;r++){
  State v=r%5==1?best:r%3==0&&sizeOf(start)?start:initial();
  Fitness f=score(v);
  for(int k=0;k<rounds;k++){
   State w=v;mutate(w,f);
   if(w==v)continue;
   Fitness g=score(w);
   if(g.val<bf.val||(g.ok==5&&g.nBad==0&&g.N)){
    bf=g;best=w;dump(w,g,r,k);
    if(g.ok==5&&g.nBad==0&&g.N){cerr<<"real bad "<<bad(w)<<endl;return 0;}
   }
   double temp=(r%5==1?.047:.14)*exp(-4.3*k/rounds);
   if(g.val<=f.val||double(rng())/4294967296.<exp((f.val-g.val)/temp)){v=w;f=g;}
  }
 }
}
