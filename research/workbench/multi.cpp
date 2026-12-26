#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <random>
#include <vector>
#include <set>
#include <cassert>
#include <cmath>
#include <numeric>
using namespace std;
constexpr int MAXT=24,N=8,BS=70,T=MAXT*BS,T4=T*4;
int n,states,b=0,ix[BS][N],bits[BS][4],lookup[256],slot[280];
int code[BS],obs[T4],par[T4],f[T4],alive[T];
int src[T4*4],dst[T4*4],foot[T4*4];
mt19937 rng;
void setup(){
 for(int i=0;i<1<<n;i++)if(popcount(unsigned(i))==4){
  code[b]=i;lookup[i]=b;int t=0;
  for(int j=0;j<n;j++)if(i>>j&1){
   bits[b][t]=j;slot[b*4+t]=j;ix[b][j]=b*4+t;t++;
  }
  b++;
 }
}
int root(int u){
 while(par[u]!=u){par[u]=par[par[u]];u=par[u];}
 return u;
}
using Perm=array<int,N>;
Perm id{0,1,2,3,4,5,6,7};
struct Edge{int s,a,t,c;Perm p;
 void flip(int x,int y){
   if(x==a||y==a)return;
   swap(p[x],p[y]);
 }
 void reset(int mode=0){
  p=id;
  if(mode==0){
   shuffle(p.begin(),p.begin()+n,rng);
   swap(p[a],*find(p.begin(),p.end(),c));
  }else if(mode==1){
   swap(p[a],p[c]);int k=rng()%3;
   while(k--)flip(rng()%n,rng()%n);
  }else if(mode==2){
   swap(p[a],p[c]);flip(rng()%5,5+rng()%(n-5));
  }else{
   swap(p[a],p[c]);Perm g=id;
   shuffle(g.begin(),g.begin()+n,rng);
   int m=rng()%(n/2+1);
   for(int i=0;i<m;i++)flip(g[2*i],g[2*i+1]);
  }
 }
};
using Net=vector<Edge>;
int eval(const Net &v,int &mass){
 const int size=b*states;
 iota(par,par+size*4,0);fill(alive,alive+size,1);mass=0;
 int K=0;
 for(auto &e:v){
  const int a=e.s*b,t=e.t*b;
  for(int j=0;j<b;j++){
   int u=0;
   for(int i:bits[j])u|=1<<e.p[i];
   int y=lookup[u];bool has=code[j]>>e.a&1;
   if(has){
    src[K]=a+j;dst[K]=t+y;foot[K]=4*a+ix[j][e.a];K++;
   }
   for(int i:bits[j])if(!has||i==e.a){
    int l=root(4*a+ix[j][i]),r=root(4*t+ix[y][e.p[i]]);
    if(l!=r)par[l]=r;
   }
  }
 }
 for(int i=0;i<4*size;i++)f[i]=root(i);
 int rem=size;
 while(rem){
  fill(obs,obs+4*size,0);
  for(int i=0;i<K;i++)if(alive[src[i]]&&alive[dst[i]])obs[f[foot[i]]]=1;
  int p=rem;
  for(int x=0;x<size;x++)if(alive[x]){
   if(!obs[f[4*x]]||!obs[f[4*x+1]]||!obs[f[4*x+2]]||!obs[f[4*x+3]]){
    rem--;alive[x]=0;
   }
  }
  mass+=size-rem;
  if(p==rem)break;
 }
 return rem;
}
Net model(int cross,int pairs,int pairs2){
 Net v;
 for(int i=0;i<cross;i++)v.push_back({0,i,1,i,id});
 for(int j=0;j<2;j++){
  int k=j==0?pairs:pairs2;
  for(int i=cross;i<cross+2*k;i+=2)v.push_back({j,i,j,i+1,id});
  for(int i=cross+2*k;i<5;i++)v.push_back({j,i,j,i,id});
 }
 return v;
}
Net chain(int m){
 Net v;
 if(m<0){
  for(int j=0;j<states;j++)for(int i=0;i<5;i+=2){
    if(i==4)v.push_back({j,i,j,i,id});
    else v.push_back({j,i,(j+1)%states,i+1,id});
  }
 }else{
  int k=m;
  for(int j=0;j<states;j++){
   for(int i=0;i<k;i++)v.push_back({j,i,(j+1)%states,i+k,id});
   for(int i=2*k;i<5;i++)v.push_back({j,i,j,i,id});
  }
 }
 return v;
}
void store(const Net &v,int r,int mass){
 cout<<r<<" "<<mass<<" ";
 for(auto &e:v){
  cout<<e.s<<"."<<e.a<<"."<<e.t<<".";
  for(int x=0;x<n;x++)cout<<e.p[x];
  cout<<" ";
 }
 cout<<endl;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);states=atoi(argv[2]);int c=atoi(argv[3]),p1=atoi(argv[4]),p2=atoi(argv[5]);rng.seed(atoi(argv[6]));
 int iters=atoi(argv[7]),length=atoi(argv[8]),quota=atoi(argv[9]);
 assert(n>=6&&n<=8&&states>=2&&states<=MAXT);
 setup();Net base=states==2?model(c,p1,p2):chain(c);
 int best=1000000,tot=0;
 for(int iter=0;iter<iters;iter++){
  auto v=base;int mode=rng()%4;
  for(auto &e:v)e.reset(mode);
  int mass,curr=eval(v,mass);
  for(int k=0;k<=length;k++){
   if(curr<best){best=curr;cerr<<"improve "<<iter<<" "<<k<<" "<<best<<" mass "<<mass<<endl;}
   if(!curr){
    store(v,curr,mass);
    if(++tot>=quota)return 0;
    break;
   }
   if(k==length)break;
   int t=rng()%v.size();auto old=v[t];
   if(rng()%4==0)v[t].reset(rng()%4);
   else{
    int a,b;do{a=rng()%n;b=rng()%n;}while(a==b||a==old.a||b==old.a);
    v[t].flip(a,b);
   }
   int q,r=eval(v,q);
   double temp=(states*b*.08+0.5)*exp(-4.3*k/length);
   double cost=(curr-r)+min(0.33,max(-.33,(q-mass)*.04/(b*states)));
   if(cost>=0||exp(cost/temp)>rng()/4294967296.){curr=r;mass=q;}
   else v[t]=old;
  }
 }
 cerr<<"best "<<best<<" total successes "<<tot<<endl;
}
