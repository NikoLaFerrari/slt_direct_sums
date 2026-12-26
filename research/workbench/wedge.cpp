#include <algorithm>
#include <cassert>
#include <utility>
#include <vector>
#include <numeric>
#include <random>
#include <cmath>
#include <iostream>
using namespace std;
constexpr int MAX=40000;
int G[MAX],L[MAX],kind[MAX],prev0[MAX],seen[MAX],rnk[MAX],good[MAX],alive[MAX];
int find(int *f,int x){int y=x;while(y!=f[y])y=f[y];while(x!=y){int z=f[x];f[x]=y;x=z;}return y;}
inline void unite(int *f,int x,int y){x=find(f,x);y=find(f,y);if(x!=y)f[x]=y;}
vector<vector<int>> sl;
vector<vector<pair<int,int>>> opts;
int n,m;
void input(){
 cin>>n>>m;assert(n*4<MAX);
 sl.resize(4*n);
 for(auto &l:sl){int s;cin>>s;l.resize(s);for(int&v:l)cin>>v;}
 opts.resize(4*m);
 for(auto &r:opts){int s;cin>>s;r.resize(s);for(auto&[x,y]:r)cin>>x>>y;}
}
int score(const vector<int>&t,int log=0){
 iota(G,G+4*n,0);
 fill(alive,alive+n,1);
 for(int j=0;j<m;j++)for(auto [x,y]:opts[4*j+t[j]])unite(G,x,y);
 for(int j=0;j<4*n;j++)G[j]=find(G,j);
 int last=n;
 while(last){
  fill(good,good+4*n,0);
  for(int j=0;j<4*n;j++)if(alive[j/4]&&!good[G[j]]){
   for(int k:sl[j])if(alive[k/4]){good[G[j]]=1;break;}
  }
  int total=0;
  for(int j=0;j<n;j++)if(alive[j]){
   bool g=true;for(int l=4*j;l<4*j+4;l++)if(!good[G[l]]){g=false;break;}
   if(!g)alive[j]=0;else total++;
  }
  if(log)cerr<<total<<" ";
  if(total==last)break;last=total;
 }
 return last;
}
int main(int argc,char**argv){
 input();mt19937 rng(atoi(argv[1]));int best=100000;
 for(int r=0;r<atoi(argv[2]);r++){
  vector<int> t(m);for(int&v:t)v=rng()%4;
  int curr=score(t);
  int rounds=atoi(argv[3]);
  for(int k=0;k<rounds;k++){
   int j=rng()%m,v=t[j];t[j]=(v+1+rng()%3)%4;
   auto f=score(t);
   if(f<best){
    best=f;cerr<<r<<" "<<k<<" score "<<f<<" ";score(t,1);cerr<<endl;
    cout<<f<<" ";for(int value:t)cout<<value;cout<<endl;
   }
   if(!best)return 0;
   double temp=18*exp(-5.*k/rounds);
   if(f<=curr||rng()/4294967296.<exp((curr-f)/temp))curr=f;else t[j]=v;
  }
 }
}
