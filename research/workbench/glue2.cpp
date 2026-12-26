// Positive-triple assignment with parity completion.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using u = uint64_t;
const int Q = 4, M = 8, E = M * M;
constexpr int sq = Q * Q;
constexpr int cub = Q * Q * Q;
constexpr u bit(int i) { return u(1) << i; }
struct Fitness {
  double val;
  int ok, used, ne;
  int before[5], after[5];
  void print() {
    cerr << " score " << fixed << setprecision(4) << val << " free " << ok
         << " t/e " << used << "/" << ne;
    for (int i = 0; i < 5; i++)
      cerr << " " << after[i] << "/" << before[i];
  }
};
mt19937 rng;
int randn(int n) { return (uint64_t(rng()) * n) >> 32; }
int a,b,mode;
int nn;
u corners[cub];
int ids[cub];
u prmask[3][Q];
int steps[] = {sq, Q, 1};
int pos[3][cub];
using Config = array<u, cub>;
u extract(u p, int i) {
  u r = 0;
  while (p) {
    int j = countr_zero(p);
    p &= p - 1;
    r |= bit(pos[i][j]);
  }
  return r;
}
// Bit-parallel singleton deletion along two or three ordinary axes.
// For each line, v contains its first bit exactly when at least two
// of the four possible values occur.
template <int ord> u peelordinary(u mask) {
  u t = mask;
  for (int i = 3 - ord; i < 3; i++) {
    auto s = steps[i];
    u v0 = mask & prmask[i][0], v1 = (mask >> s) & prmask[i][0],
      v2 = (mask >> (2 * s)) & prmask[i][0],
      v3 = (mask >> (3 * s)) & prmask[i][0];
    u v = ((v0 | v1) & (v2 | v3)) | (v0 & v1) | (v2 & v3);
    v |= v << s;
    v |= v << (2 * s);
    t &= v;
  }
  return t;
}
inline void strip(u *t, int n, int s) {
  u seen = 0, twice = 0;
  for (int k = 0; k < n * s; k += s) {
    twice |= seen & t[k];
    seen |= t[k];
  }
  for (int k = 0; k < n * s; k += s)
    t[k] &= twice;
}
int countall(const u *x, int n) {
  int ret = 0;
  for (int i = 0; i < n; i++)
    ret += popcount(x[i]);
  return ret;
}
template <int ord> void process(u *x, int m, int n, Fitness &h, int i) {
  int N = m * n;
  int before = h.before[i] = countall(x, N), last = before;
  while (last) {
    for (int j = 0; j < m; j++)
      strip(x + j * n, n, 1);
    if (m > 1)
      for (int j = 0; j < n; j++)
        strip(x + j, m, n);
    for (int j = 0; j < N; j++)
      x[j] = peelordinary<ord>(x[j]);
    int r = countall(x, N);
    if (r == last)
      break;
    last = r;
  }
  h.after[i] = last;
  if (!last)
    h.ok++;
  else
    h.val += 0.7 + double(last) / before;
}

bool odd(u p){
  for(int i=0;i<3;i++){
    int s=steps[i];
    u v=(p^(p>>s)^(p>>(2*s))^(p>>(3*s)))&prmask[i][0];
    if(v)return true;
  }
  return false;
}
u core(u p){
  while(p){u v=peelordinary<3>(p);if(p==v)break;p=v;}
  return p;
}
u rmone(u r){
  int t=randn(popcount(r));while(t--)r&=r-1;return r&-r;
}
u box(int s){
  u p=1;
  for(int i=0;i<3;i++){
    int x=randn(s),y=randn(s-1);if(y>=x)y++;
    p=(p<<(x*steps[i]))|(p<<(y*steps[i]));
  }
  return p;
}
u primary;
u gen(int style){
  if(style==0)return box(3);
  if(style==1)return box(4);
  if(style==2)return box(3)|box(3);
  u x=style==3?primary:~u(0);
  if(style==4){
   for(int i=0;i<3;i++){
    int h=randn(3);
    if(h!=0)x&=~prmask[i][randn(4)];
   }
  }
  u s=x;
  while(s){
    u t=rmone(s);s^=t;
    u y=core(x^t);
    if(y){x=y;s&=y;}
  }
  return x;
}
int palette;
vector<u> seeds;
u pick(){return seeds[randn(seeds.size())];}

using Mask = unsigned;
struct State {Config v; array<Mask,cub> edits;};
struct Completer {
 int n,m;
 vector<vector<Mask>> by;
 Completer(int m,int n):n(n),m(m){
    assert(n*m<=20);
    by.resize(1<<(n*m));
    for(unsigned s=1;s<by.size();s++){
       char r[8]={},c[8]={};
       for(int i=0;i<m;i++)for(int j=0;j<n;j++)
          if(s>>(i*n+j)&1){r[i]++;c[j]++;}
       Mask forced=0,candidate=0;
       for(int i=0;i<m;i++)if(r[i]==1)forced|=1u<<i;else if(r[i])candidate|=1u<<i;
       for(int j=0;j<n;j++)if(c[j]==1)forced|=1u<<(m+j);else if(c[j])candidate|=1u<<(m+j);
       unsigned rmask=(1<<m)-1,cmask=((1<<(m+n))-1)^rmask;
       vector<Mask> sol;
       unsigned zero=1u<<(m+n);
       for(int k=0;k<=3;k++){
        if(k>0&&sol.size()&&sol[0]==forced)break;
        for(unsigned w=0;w<zero*2;w++){
          if((w&~(candidate|zero))||popcount(w)!=k)continue;
          auto z=forced|w;
          if(popcount(z&(rmask|zero))==1||popcount(z&(cmask|zero))==1)continue;
          bool sup=false;for(auto old:sol)if((old&z)==old)sup=true;
          if(!sup)sol.push_back(z);
        }
       }
       if(sol.empty()){cerr<<"bad s="<<s<<endl;abort();}
       by[s]=sol;
    }
 }
 void fill(const State& st,u* layer){
   array<Mask,64> sites{};
   u live=0;
   for(int i=0;i<m;i++)for(int j=0;j<n;j++){
     int k=(i+1)*b+j+1;
     u v=layer[k]=st.v[k];live|=v;
     while(v){sites[countr_zero(v)]|=1u<<(i*n+j);v&=v-1;}
   }
   while(live){
     int x=countr_zero(live);
     const auto &sol=by[sites[x]];
     unsigned z=sol[st.edits[x]%sol.size()];
     while(z){
       int i=countr_zero(z);z&=z-1;
       int k=i<m?(i+1)*b:i<m+n?i-m+1:0;
       layer[k]|=bit(x);
     }
     live&=live-1;
   }
 }
};
Completer* work;

Fitness score(const State &st,u* dst=nullptr){
  const auto &v=st.v;
  Fitness h{};
  u layer[E]={},p[E]={},q[E]={},covered=0;
  int row[10]={},col[10]={},edges=0,total=0,total1=0;
  for(int i=1;i<a;i++) for(int j=1;j<b;j++){
    int k=i*b+j;
    u x=v[k];layer[k]=x;
    if(!x)continue;
    row[i]++;col[j]++;edges++;h.ne+=odd(x);total+=popcount(x);
    
    covered|=x;
  }
  h.used=edges;
  if(!edges){h.val=1e6;return h;}
  work->fill(st,layer); if(dst)copy(layer,layer+a*b,dst);
  int single=0;
  for(int i=1;i<a;i++)single+=row[i]==1;
  for(int j=1;j<b;j++)single+=col[j]==1;
  for(int i=0;i<a*b;i++){p[i/b]|=layer[i];q[i%b]|=layer[i];}
  int lack=0;
  for(int i=1;i<a;i++)for(int j=1;j<b;j++){
    u x=v[i*b+j];if(!x)continue;
    lack+=!(x&~p[0]);lack+=!(x&~q[0]);
  }
  process<3>(p,1,a,h,0);
  process<3>(q,1,b,h,1);
  for(int i=0;i<3;i++){
    for(int s=0;s<a*b;s++)p[s]=extract(layer[s],i);
    process<2>(p,a,b,h,i+2);
  }
  double val=0;
  for(int i=0;i<5;i++){
    val+=double(h.after[i])/(h.before[i]+0.01);
    total1+=h.after[i]>0;
  }
  h.val=val+.21*total1+0.20*single+0.087*lack;
  return h;
}
void mutate(Config &v,int keep){
  int i,j;do{i=(1+randn(a-1))*b+(1+randn(b-1));}while(!v[i]);
  j=(1+randn(a-1))*b+(1+randn(b-1));
  if(keep&&!v[j])j=i;
  int k=randn(100);
  if(!keep&&k<10){v[i]=0;return;}
  if(k<18){swap(v[i],v[j]);return;}
  if(k<31){v[j]=pick();return;}
  u r=v[i];
  if(k<57){
    int t=randn(3),x=randn(4),y=randn(3);if(y>=x)y++;
    if(y<x)swap(x,y);
    u l=r&prmask[t][x],q=r&prmask[t][y];
    int d=(y-x)*steps[t];
    if(!l&&!q)return;
    switch(randn(4)){
      case 0:r=r|(l<<d)|(q>>d);break;
      case 1:r=(r^q)|(l<<d);break;
      default:r=(r^l^q)|(l<<d)|(q>>d);
    }
    r=core(r);
    if(r)v[i]=r;
    return;
  }
  if(k<64){
   u x=v[j]?v[j]:pick();
   int t=randn(3);
   r=core(t==0?r^x:t==1?r&x:r|x);
   if(r)v[i]=r;
   return;
  }
  if(k<70){
    u s=box(randn(2)+3);
    u z=core((r^s));if(z)v[i]=z;return;
  }
  for(int p=0;p<10;p++){
   u z=r;
   if(k<85)z^=rmone(r);
   else{int rep=1+randn(5);while(rep--)z^=bit(randn(64));}
   z=core(z);if(z&&z!=r){v[i]=z;return;}
  }
}

void init(){
  for (int x = 0; x < Q; x++)
    for (int y = 0; y < Q; y++)
      for (int z = 0; z < Q; z++) {
        int s = x * sq + y * Q + z;
        prmask[0][x] |= bit(s);prmask[1][y] |= bit(s);prmask[2][z] |= bit(s);
        pos[0][s] = y * Q + z;pos[1][s] = x * Q + z;pos[2][s] = x * Q + y;
        if(x<3&&y<3&&z<3)primary|=bit(s);
      }
  for(int t=0;t<5000;t++)seeds.push_back(gen(randn(6)));
}
void dump(const State &st,Fitness f,int k){u c[E]={};score(st,c);
 cout<<"["<<a<<","<<b<<",[";for(int i=0;i<a*b;i++){if(i)cout<<",";cout<<c[i];}cout<<"]]"<<endl;
 cerr<<k;f.print();cerr<<"\n";
}
int main(int argc,char **argv){
 a=atoi(argv[1])+1;b=atoi(argv[2])+1;int seed=atoi(argv[3]),reps=atoi(argv[4]),rounds=atoi(argv[5]);int keep=atoi(argv[6]);
 assert(a<=M&&b<=M&&a>=3&&b>=3);rng.seed(seed);init();
 work=new Completer(a-1,b-1); State bc{};Fitness best{};best.val=1e9;
 for(int k=0;k<reps;k++){
  State v{};
  for(auto &e:v.edits)e=rng();
  if(k%4==3)v=bc;
  else for(int i=1;i<a;i++)for(int j=1;j<b;j++)if(keep?(i==j||j==(i%(b-1))+1):(randn(5)>1||i==j))v.v[i*b+j]=pick();
  Fitness f=score(v);
  for(int z=0;z<rounds;z++){
   auto w=v;
   if(randn(10)<7)mutate(w.v,keep);
   else{
     u x=0;for(auto r:w.v)x|=r;
     int l=randn(4)?1:randn(10)+1;
     for(int p=0;p<l;p++)w.edits[countr_zero(rmone(x))]=rng();
   }
   auto g=score(w);
   if(g.val<best.val){best=g;bc=w;dump(bc,best,k);if(g.ok==5)return 0;}
   double temp=(k%4==3?.065:.18)*exp(-4.1*z/rounds);
   if(g.val<=f.val||exp((f.val-g.val)/temp)*4294967296.>double(rng())){f=g;v=w;}
  }
 }
}
