#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <chrono>
using namespace std;
#ifndef LEN
#define LEN 9
#endif
constexpr int n=LEN,N=1<<n,num=n*(n-1)*(n-2)/6;
using W=uint64_t;
struct RNG{
 W state;
 unsigned operator()(){
   state^=state<<13;state^=state>>7;state^=state<<17;
   return state>>20;
 }
 int idx(unsigned s){return ((W)operator()()*s)>>32;}
 double unit(){return operator()()*0x1p-32;}
 bool coin(){return (operator()()&1);}
 int bit(W z){return countr_zero(z);}
 int setbit(W z){
   assert(z);
   int pos=idx(popcount(z));
   while(pos--)z&=z-1;
   return bit(z);
 }
 void scramble(int*v,int m){for(int i=m-1;i>0;i--)swap(v[i],v[idx(i+1)]);}
} rng{780141};
struct triple{int i,j,k,t;};
triple all[num];
int typ[N][num];
W forbid[num][4][N/64],nonsing[N/64];
int bits[N],Wcost[N];
void init(){
 int s=0;
 for(int k=0;k<n;k++)for(int j=0;j<k;j++)for(int i=0;i<j;i++)all[s++]={i,j,k,(1<<i)+(1<<j)+(1<<k)};
 assert(s==num);
 for(int x=0;x<N;x++){
  bits[x]=popcount((unsigned)x);
  if(bits[x]>=2)nonsing[x>>6]|=W(1)<<(x&63);
  for(int z=0;z<num;z++){
   auto [i,j,k,t]=all[z];
   int p=((x>>i)&1)+2*((x>>j)&1)+4*((x>>k)&1);
   int h=typ[x][z]=p==6?0:p==5?1:p==3?2:p==7?3:-1;
   if(h>=0)forbid[z][h][x>>6]|=W(1)<<(x&63);
  }
  Wcost[x]=100;
 }
}
struct fam{
 W active=0,cols[n]={},chosen[N/64]={};
 int rows[64]={};
 void add(int x){
  assert(!contains(x));
  int slot=countr_zero(~active);assert(slot<64);
  W b=W(1)<<slot;active|=b;
  rows[slot]=x;
  for(int i=0;i<n;i++)if(x>>i&1)cols[i]|=b;
  chosen[x>>6]|=W(1)<<(x&63);
 }
 void drop(W m){
  if(!m)return;
  active&=~m;
  for(auto&v:cols)v&=active;
  while(m){
   int x=rows[countr_zero(m)];
   chosen[x>>6]&=~(W(1)<<(x&63));
   m&=m-1;
  }
 }
 bool contains(int x)const{return (chosen[x>>6]>>(x&63))&1;}
 inline W sets(int z,W *v)const{
  auto [i,j,k,t]=all[z];
  W x=cols[i],y=cols[j],w=cols[k],xyz=x&y&w;
  v[0]=(y&w)^xyz;v[1]=(x&w)^xyz;v[2]=(x&y)^xyz;v[3]=xyz;return xyz;
 }
 void complete(){
  W possible[N/64];
  for(int i=0;i<N/64;i++)possible[i]=nonsing[i]&~chosen[i];
  for(;;){
   for(int z=0;z<num;z++){
    W v[4];sets(z,v);
    unsigned use=(!v[0])+2*(!v[1])+4*(!v[2])+8*(!v[3]);
    assert(use);
    if(!(use&(use-1))){
     auto row=forbid[z][countr_zero(use)];
     for(int i=0;i<N/64;i++)possible[i]&=~row[i];
    }
   }
   int count=0;
   for(W w:possible)count+=popcount(w);
   if(!count)break;
   int ind=rng.idx(count),i=0;
   while(ind>=popcount(possible[i]))ind-=popcount(possible[i++]);
   W w=possible[i];while(ind--)w&=w-1;
   int b=countr_zero(w);
   int x=i*64+b;
   possible[i]^=W(1)<<b;
   add(x);
  }
  assert(popcount(active)<=1+n+n*(n-1)/2);
 }
 int size()const{return popcount(active);}
 int list(int* out)const{
  W w=active;int j=0;while(w){int i=countr_zero(w);out[j++]=rows[i];w&=w-1;}
  return j;
 }
 void reset(){
  *this=fam{};
  add(0);
  for(int i=0;i<n;i++)add(1<<i);
  complete();
 }
 void mutate(int x){
  assert(!contains(x));
  int start=rng.idx(num),dir=rng.coin()?1:-1;
  for(int j=0,z=start;j<num;j++,z=(z+num+dir)%num){
   int t=typ[x][z];
   if(t<0)continue;
   W v[4];sets(z,v);
   if(v[t])continue;
   int a=t^1,b=t^2,c=t^3;
   if(!v[a]||!v[b]||!v[c])continue;
   if(rng.coin())swap(a,b);
   if(rng.coin())swap(a,c);
   if(rng.idx(7)){
    if(popcount(v[b])<popcount(v[a]))a=b;
    if(popcount(v[c])<popcount(v[a]))a=c;
   }
   drop(v[a]);
  }
  add(x);complete();
 }
};
struct pairset{
 fam f[2];
 int cnt[N],un[N],nmiss;
 double score;
 void calc(){
  fill(cnt,cnt+N,0);
  int a[64],b[64];int na=f[0].list(a),nb=f[1].list(b);
  for(int i=0;i<na;i++)for(int j=0;j<nb;j++)cnt[a[i]|b[j]]++;
  nmiss=0;score=0;
  for(int i=0;i<N;i++){
   switch(cnt[i]){
    case 0:un[nmiss++]=i;score+=Wcost[i];break;
    case 1:score+=11;break;
    case 2:score+=3;break;
    case 3:score+=1;break;
   }
  }
  score-=2.0*(na+nb);
 }
 void move(const pairset&src){
  f[0]=src.f[0];f[1]=src.f[1];
  int k=rng.idx(2);
  int x=-1;
  if(rng.idx(10)){
   int y=src.un[rng.idx(src.nmiss)];
   const fam &b=f[1-k];
   W w=b.active,options=0;
   int big=0;
   while(w){
    int i=countr_zero(w);w&=w-1;
    int z=b.rows[i];
    if(z&~y)continue;
    int wgt=bits[z];
    if(wgt>big&&rng.idx(3))options=0;
    if(wgt>=big||!rng.idx(4))options|=W(1)<<i;
    big=max(big,wgt);
   }
   int z=b.rows[rng.setbit(options)];
   x=y^z;
   if(rng.idx(3)==0)x|=rng()&z;
  }else{
   do{x=rng.idx(N);}while(f[k].contains(x)||bits[x]>5);
  }
  f[k].mutate(x);calc();
 }
 void save(int it,string file){
  cout<<it<<" missed "<<nmiss<<" sizes "<<f[0].size()<<","<<f[1].size()<<" cost "<<score<<endl;
  ofstream out(file);
  for(int j=0;j<2;j++){
   for(int x=0;x<N;x++)if(f[j].contains(x))out<<x<<" ";
   out<<endl;
  }
 }
};
int main(int argc,char**argv){
 init();
 int steps=atoi(argv[1]),duration=atoi(argv[2]);
 rng.state+=atoi(argv[3]);
 string file=argv[4];
 auto start=chrono::steady_clock::now();
 int best=N,iter=0;
 for(int run=0;;run++){
  pairset a,b;
  a.f[0].reset();a.f[1].reset();a.calc();
  int local=N;double peak=a.score;
  for(int i=0;i<steps;i++,iter++){
   if(!a.nmiss){a.save(iter,file);return 0;}
   b.move(a);
   if(b.nmiss<best){best=b.nmiss;b.save(iter,file);if(!best)return 0;}
   if(b.nmiss<local)local=b.nmiss;
   if(b.score<peak)peak=b.score;
   double temp=140*pow(0.06,1.*i/steps);
   if(b.score<=a.score||rng.unit()<exp((a.score-b.score)/temp))a=b;
   if((iter&8191)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>=duration){
    cout<<"finished at "<<iter<<endl;return 0;
   }
  }
  if(!(run%10))cout<<"run "<<run<<" "<<local<<" "<<peak<<endl;
 }
}
