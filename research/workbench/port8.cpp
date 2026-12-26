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
     {
       // Missing j. All 4 labels except one must be fixed.
       for(int p=0;p<256;p++){
        int free=-1;
        for(int v=0;v<4;v++){
          int t=v+(v>=i),q=stepA[v+1],x=p/q%4;
          if((t!=j && x==w/stepA[t]%4)||(t<2&&x==0))continue;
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


int variant=0;

using AM=array<Four,4>;
vector<AM> types[5120][2];
void prepare2(){
 for(int e=0;e<5120;e++){
   int w=e/5,j=e%5;
   if(!test(can,w)||j<2||j==4)continue;
   for(int i=0;i<2;i++){
    if(w/stepA[i]%4)continue;
    int m=proj[i][w];
    int req=m/stepA[j]%4;
    int order[]={0,1,2,4,8,3,5,6,9,10,12,7,11,13,14};
    for(int q:order){
      if((q>>req&1)||q>=(1<<wid[j]))continue;
      AM A{};
      for(int p=0;p<256;p++){
        int g=0;
        for(int v=0;v<4;v++){
          int t=v+1,d=stepA[t],a=p/d%4;
          bool changes=(t==j)?!(q>>a&1):(a!=m/d%4&&(v||a));
          if(changes)g|=1<<v;
        }
        if(popcount(unsigned(g))==1)A[countr_zero(unsigned(g))][p/64]|=bit(p%64);
      }
      types[e][i].push_back(A);
      if(variant&1)break;
    }
   }
 }
}
inline void mor(AM&a,const AM&b){
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)a[i][j]|=b[i][j];
}
int switches(const State&t,const Four*p,int n,const Fitness&h){
 Masks cur{};int bads=0;
 for(int k=0;k<n;k++){
   int e=badlist[k];Masks tmp=cur;
   for(int i=0;i<5;i++){
    mor(tmp[i],mk[e][i]);
    if(!h.post[i]&&!empty(p[i],tmp[i])){bads++;goto next;}
   }
   cur=tmp;
   next:;
 }
 int soft=0,pen=0,req=0,hits=0;
 for(int pass=0;pass<1+!!(variant&2);pass++){
  for(int j=2;j<4;j++)for(int k=0;k<16;k++){
   if((k/4&&k%4)||(!pass&&!k)||(pass&&k))continue;
   u x=t[k]&~good(t[k],j-2);
   while(x){
    int w=64*k+countr_zero(x),e=5*w+j;x&=x-1;soft++;
    int z=k%4?0:1;
    for(int q=0;q<1+(!k);q++){
     int i=z^q,idx=proj[i][w],d=j-1;
     if(h.post[i]||(cur[i][d][idx/64]&bit(idx%64)))goto done;
     auto c=cur[i];c[d][idx/64]|=bit(idx%64);c[d][0]|=bit(idx%64);
     if(!empty(p[i],c)){hits++;continue;}
     bool first=true;
     for(auto &add:types[e][i]){
      auto b=cur[i];mor(b,add);
      if(empty(p[i],b)){
        cur[i]=b;req+=!first;goto done;
      }
      first=false;
     }
     if(!(variant&4))cur[i]=c;
    }
    pen++;
    done:;
   }
  }
 }
 return (bads*100+pen)*1000+soft+3*req+4*hits;
}
Fitness score(const State&t){
 Four all[5];
 Fitness h{};
 int n=h.N=sizeOf(t);
 if(!n){h.val=1e6;return h;}
 h.nBad=bad(t);
 h.val=.116*h.nBad+max(0,70-n)*.091+max(0,n-255)*.002;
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
 if(h.nBad<=28&&h.ok>=3) {
     int k=switches(t,all,h.nBad,h);
     int hard=k/100000,pen=k/1000%100,soft=k%1000;
     h.val-=(h.nBad-hard)*.112;
     h.val+=(variant&8?.10:.054)*pen+.0009*soft;
     h.nBad=hard+pen;
 }else h.val+=.16;
 if(h.ok<5)h.val+=.18*(5-h.ok);
 return h;
}

using Box=array<unsigned,27>;
vector<int> validg;
array<State,27*16> cube;
int at(int i,int j,int k,int l,int t){return i*256+j*64+k*16+l*4+t;}
bool valid(int p){
 for(int i=0;i<4;i++){
  int base=15<<(i*4);
  if(popcount(unsigned(p&base))==1||popcount(unsigned((p>>i)&0x1111))==1)return false;
 }
 return true;
}
void setup(){
 for(int i=1;i<=65535;i++)if(valid(i)){
  bool ok=true;
  for(int j=0;j<16;j++)if((i>>j&1)&&(j/4>=wid[2]||j%4>=wid[3]))ok=false;
  if(ok)validg.push_back(i);
 }
 for(int z=0;z<27;z++)for(int j=0;j<16;j++){
  int a=1+z/9,b=1+z/3%3,c=1+z%3;
  for(int x:{0,a})for(int y:{0,b})for(int t:{0,c})put(cube[z*16+j],at(x,y,j/4,j%4,t));
 }
}
State unbox(const Box &v){
 State q{};
 for(int z=0;z<27;z++)for(unsigned c=v[z];c;c&=c-1){
   auto &t=cube[z*16+countr_zero(c)];
   for(int j=0;j<16;j++)q[j]^=t[j];
 }
 return q;
}
int already(const Box&c){
 int k=randn(27);if(c[k])return k;
 for(int i=k+1;i<k+27;i++)if(c[i%27])return i%27;
 return k;
}
unsigned nonzero(){
 if(randn(10)<4){
   int a=randn(wid[2]),b=randn(wid[2]-1),c=randn(wid[3]),d=randn(wid[3]-1);b+=b>=a;d+=d>=c;
   return (1<<(4*a+c)) | (1<<(4*a+d))|(1<<(4*b+c))|(1<<(4*b+d));
 }
 return validg[randn(validg.size())];
}
void step(Box&v){
 int a=already(v),b=randn(27),r=randn(100);
 if(r<17){swap(v[a],v[b]);return;}
 if(r<30){v[b]=nonzero();return;}
 if(r<37){v[b]=v[a];return;}
 if(r<50){v[a]=0;return;}
 if(r<57){v[a]=nonzero();return;}
 int axis=randn(3),d=axis==0?1:axis==1?3:9;
 int t=a-(a/d%3)*d;
 int s=t+randn(3)*d;
 bool require=randn(2);
 for(int z=0;z<20;z++){
  int j=randn(wid[2])*4+randn(wid[3]);
  unsigned p=1<<j;if(r>90&&randn(2))p=nonzero();
  if(require&&!valid(v[a]^p))continue;
  if(r>=75&&s!=a){if(require&&!valid(v[s]^p))continue;v[s]^=p;}
  v[a]^=p;return;
 }
}
void dump(const State&w,const Fitness &g,int rep,int k){
 cout<<"[4,4,[";for(int z=0;z<16;z++){if(z)cout<<",";cout<<w[z];}cout<<"]]"<<endl;
 cerr<<rep<<"."<<k<<" val "<<g.val<<" N "<<g.N<<" bad "<<g.nBad<<" actual "<<bad(w)<<" ok "<<g.ok;
 for(int i=0;i<5;i++)cerr<<" "<<g.post[i]<<"/"<<g.pre[i];cerr<<"\n";
}
int main(int argc,char **argv){
 mode=atoi(argv[1]);for(int i=0;i<5;i++)wid[i]=argv[2][i]-48;int seed=atoi(argv[3]);
 rng.seed(seed);int reps=atoi(argv[4]),rounds=atoi(argv[5]);init();prep();setup();variant=atoi(argv[6]);prepare2();
 Box start{};int id,k;
 if(argc>7)while(cin>>id>>k)start[9*(id/100-1)+3*(id/10%10-1)+id%10-1]=k;
 Box best=start; Fitness bf{};bf.val=1e5;int total=0;
 for(int r=0;r<reps;r++){
  Box v;
  if(r%5==0&&start!=Box{})v=start;
  else if(r%5<3&&r)v=best;
  else{
   v={};int choices=7+randn(12);
   for(int i=0;i<choices;i++)v[randn(27)]=nonzero();
  }
  Fitness f=score(unbox(v));
  for(int n=0;n<rounds;n++){
    Box w=v;step(w);
    if(randn(10)==0)step(w);if(w==v||w==Box{})continue;
    auto u=unbox(w);Fitness g=score(u);
    if(g.val<bf.val||(g.ok==5&&g.nBad==0&&g.N)){
      bf=g;best=w;dump(u,g,r,n);if(g.ok==5&&g.nBad==0&&g.N)return 0;
    }else if(g.ok==5&&g.nBad<=2&&randn(500)==0&&total<500){dump(u,g,r,n);total++;}
    double temp=(r%5==1?.052:r%5==2?.112:.216)*exp(-4.3*n/rounds);
    if(g.val<=f.val||double(rng())/4294967296.<exp((f.val-g.val)/temp)){v=w;f=g;}
  }
 }
}
