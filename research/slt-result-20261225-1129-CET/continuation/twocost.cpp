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
#define LEN 7
#endif
constexpr int n=LEN,N=1<<n;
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
 void scramble(int*v,int m){for(int i=m-1;i>0;i--)swap(v[i],v[idx(i+1)]);}
} rng{780141};
int wt[N],off[N];
vector<int>seg[n+1][n+1];
double freq[N],pay[N][n+1];
double p0,lam;
void init(){
 for(int i=0;i<N;i++){
  wt[i]=popcount((unsigned)i);
  freq[i]=pow(p0,wt[i])*pow(1-p0,n-wt[i])/n;
  for(int j=0;j<=n;j++)
    pay[i][j]=(1-lam)*wt[i]-lam*j;
 }
 for(int a=0;a<n;a++)for(int b=a+1;b<=n;b++){
  for(int i=1;i<N;i++)if(wt[i]>a&&wt[i]<=b)seg[a][b].push_back(i);
  sort(seg[a][b].begin(),seg[a][b].end(),[](int a,int b){return wt[a]<wt[b];});
 }
}
constexpr int maxc=4;
struct F{
int ck[N],cnt[N][N],miss[N];
struct Log{int y,old;}logv[N*n*2];
int nlog=0;
void resize(int y,int u,bool note=true){
 int v=ck[y];if(u==v)return;
 if(note)logv[nlog++]={y,v};
 ck[y]=u;
 if(u<v){
  for(int s:seg[u][v])if(++cnt[s][y&s]==1)--miss[s];
 }else{
  for(int s:seg[v][u])if(!--cnt[s][y&s])++miss[s];
 }
}
void reset(){
 fill(ck,ck+N,n);
 for(int i=1;i<N;i++)miss[i]=1<<wt[i];
 for(auto& row:cnt)fill(row,row+N,0);
 resize(0,0,false);
 nlog=0;
}
void alter(int y,int cost){
 int old=ck[y];assert(cost<old);
 resize(y,cost);
 for(int s:seg[cost][old])if(!miss[s]){
  int h=wt[s],best=-1;unsigned penalty=~0u;
  for(int p=s;p;p=(p-1)&s){
   if(p==(y&s))continue;
   unsigned v=0;
   int c=s^(N-1);
   for(int u=c;;u=(u-1)&c){
    int w=ck[p|u];
    if(w<h)v+=64+(h-w)*min(150,1<<min(7,h-w));
    if(!u)break;
   }
   v+=rng.idx(128);
   if(v<penalty)best=p,penalty=v;
  }
  assert(best>0);
  int c=s^(N-1);
  for(int u=c;;u=(u-1)&c){
   int x=best|u;
   if(ck[x]<h)resize(x,h<=maxc?h:n);
   if(!u)break;
  }
  assert(miss[s]>0);
 }
}

 void rollback(){
  while(nlog){auto [t,v]=logv[--nlog];resize(t,v,false);}
 }
 void check(){
  for(int i=1;i<N;i++){
   int vals[N]={};int total=0;
   for(int x=0;x<N;x++)if(ck[x]<wt[i])total+=!vals[x&i]++;
   assert(total<(1<<wt[i]));
  }
 }
} A,B;
int M[N],bestx[N],besty[N];
double eval(){
 int row[N],nr=0;
 for(int y=0;y<N;y++){
  M[y]=min(A.ck[y],B.ck[y]);bestx[y]=A.ck[y]<=B.ck[y]?y:0;besty[y]=y^bestx[y];
  if(y&&B.ck[y]<maxc)row[nr++]=y;
 }
 for(int x=1;x<N;x++)if(A.ck[x]<maxc){
  int w=A.ck[x];
  for(int i=0;i<nr;i++){
   int y=row[i];int z=x|y,t=w+B.ck[y];
   if(t<M[z])M[z]=t,bestx[z]=x,besty[z]=y;
  }
 }
 double cost=0;
 for(int x=0;x<N;x++)cost+=M[x]*freq[x];
 return cost;
}
void save(string file,int it,double val){
 cerr<<"it "<<it<<" p "<<p0<<" d "<<val<<" ratio "<<2/val<<endl;
 ofstream o(file);
 for(F*f:{&A,&B}){
  for(int x:f->ck)o<<x<<" ";
  o<<endl;f->check();
 }
}
int main(int ac,char**av){
 int sec=atoi(av[1]),steps=atoi(av[2]);rng.state+=atoi(av[3]);p0=atof(av[4]);lam=.5;
 string file=av[5];
 init();
 auto start=chrono::steady_clock::now();
 double best=1e40;
 int it=0;
 for(int run=0;;run++){
  A.reset();B.reset();
  if(ac>6){
    ifstream in(av[6]);
    for(F*f:{&A,&B})for(int x=0;x<N;x++){int y;in>>y;f->resize(x,y,false);}
  }
  double current=eval();
  for(int i=0;i<steps;i++,it++){
   F*f=rng.coin()?&A:&B;f->nlog=0;
   if((it&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>=sec){
    cerr<<"finished at "<<it<<endl;return 0;
   }
   int x=1+rng.idx(N-1);
   if(rng.coin()){
     int y=1+rng.idx(N-1);
     if(M[y]>M[x])x=y;
     if(rng.coin()&&M[x]>=2){
       int b=rng.idx(N)&x;if(b)x=b;
     }
   }
   if(f->ck[x]<=1)continue;
   int t=min(f->ck[x]-1,maxc);
   if(M[x]<=t&&M[x]>=2)t=M[x]-1;
   int j=1+rng.idx(t);
   f->alter(x,j);
   double val=eval();
   double temp=(0.6*pow(.015,1.*i/steps))/N;
   if(val<best-1e-11){best=val;save(file,it,val);}
   if(val<=current||rng.unit()<exp((current-val)/temp))current=val;
   else f->rollback();
  }
 }
}
