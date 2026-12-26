#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
#include <iostream>
#include <random>
#include <string>
using namespace std;
struct actor {
 int n,x,y,mask;
 vector<int> flags,loops;
 vector<vector<int>> next;
 void link(int a,int b,int at){
    flags[a] |= 1<<at; flags[b] |= 1<<at;
    next[at][a]=b; next[at][b]=a;
 }
 actor(int n,int x,int y,int mask): n(n),x(x),y(y),mask(mask),flags(n+1),loops(n+1),next(n,vector<int>(n+1,-1)){
    link(0,1,x);link(0,2,y);
    int h=3;
    for(int i=0;i<n;++i)if(i!=x&&i!=y){
       bool pick=mask>>i&1;
       if(!(mask>>(i+n)&1)){
         link(pick?1:2,h,i);
         loops[h]=1<<(pick?x:y); flags[h]|=loops[h];
       }
       ++h;
    }
 }
 void show(){cout<<x<<":";for(int i=0;i<n;++i)if(i!=x&&i!=y&&mask>>i&1)cout<<i;
 cout<<" "<<y<<":";for(int i=0;i<n;++i)if(i!=x&&i!=y&&!(mask>>i&1)&&!(mask>>(i+n)&1))cout<<i;cout<<"; ";}
};
struct Game {
 int n,r,base,N;
 vector<actor> A;
 vector<int> coeff;
 vector<uint8_t> good;
 vector<int> mask;
 vector<int> active;
 Game(int r,int n): n(n),r(r),base(n+1),N(1){
  for(int i=0;i<r;++i){coeff.push_back(N);N*=base;}
  good.resize(N);mask.resize(N);active.reserve(N);
 }
 void init(int id,int k,int have,int free){
  if(k<0){
    good[id]=(have+1==1<<n);
    if(good[id]){active.push_back(id);mask[id]=have^free;}
    return;
  }
  for(int i=0;i<base;++i){
    if(!A[k].flags[i])continue;
    init(id+i*coeff[k],k-1,have|A[k].flags[i],free|A[k].loops[i]);
  }
 }
 inline bool test(int id,int site){
    int stack[128],len=1;
    stack[0]=id;
    for(int k=0;k<r;++k){
       int c=coeff[k],v=id/c%base,u=A[k].next[site][v];
       if(u<0)continue;
       int delta=(u-v)*c;
       int old=len;
       for(int i=0;i<old;++i){
          int b=stack[i]+delta;
          if(good[b])return true;
          stack[len++]=b;
       }
    }
    return false;
 }
 int solve(){
   active.clear();init(0,r-1,0,0);
   while(active.size()){
      int pos=0;
      for(int id:active){
          int b=mask[id];bool valid=true;
          while(b){
              if(!test(id,__builtin_ctz(b))){valid=false;break;}
              b&=b-1;
          }
          if(valid)active[pos++]=id;else good[id]=0;
      }
      if(pos==(int)active.size())break;
      active.resize(pos);
   }
   return active.size();
 }
 void show(){for(auto a:A)a.show();cout<<endl;}
};
int main(int argc,char**argv){
 int r=stoi(argv[1]),n=stoi(argv[2]),trials=stoi(argv[3]),deg=stoi(argv[4]),seed=stoi(argv[5]);mt19937 gen(seed);
 Game g(r,n);
 int m=(1<<n)-1;
 for(int i=0;i<trials;++i){
    int t=min(n, 2+int(gen()%max(1,n-1))),mode=gen()%5;
    g.A.clear();
    for(int j=0;j<r;++j){
       int x=gen()%t,y=gen()%t;
       while(y==x)y=gen()%t;
       if(mode==0){x=j%t;y=(x+1)%t;}
       if(mode==1){x=0;y=1+(j%(t-1));}
       if(mode==2){x=(j*2)%t;y=(x+1)%t;}
       if(mode==3&&t%2==0){x=j%(t/2);y=x+t/2;}
       if(x>y)swap(x,y);
       int u=m^1<<x^1<<y;
       int off=0;
       if(argc>6)while(__builtin_popcount(u)>stoi(argv[6])){int b=1<<(gen()%n);off|=u&b;u&=~b;}
       int v=gen()&u;
       while(!v||v==u||(deg>0&&max(__builtin_popcount(v),__builtin_popcount(u^v))>deg)||(deg<0&&min(__builtin_popcount(v),__builtin_popcount(u^v))!=-deg))v=gen()&u;
       g.A.emplace_back(n,x,y,v|(off<<n));
    }
    int z=g.solve();
    if(z){cout<<i<<" "<<z<<" mode "<<mode<<" t "<<t<<" ";g.show(); if(i>10)return 0;}
    if(i>0 && i%50000==0)cerr<<"tested "<<i<<endl;
 }
 cerr<<"Finished "<<trials<<endl;
}
