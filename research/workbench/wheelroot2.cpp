#include <algorithm>
#include <array>
#include <unordered_map>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#include <random>
#include <set>
#include <chrono>
#include <numeric>
using namespace std;
using B=uint64_t;
B bit(int i){return B(1)<<i;}
#define each(k,x) for(B tmp##k=(x),k=0;tmp##k&&((k=countr_zero(tmp##k)),true);tmp##k&=tmp##k-1)
constexpr int M=64;
struct Graph{
 int n=0,v=0;
 int edge[M][2];B inc[M]={};B sides[M][2];
 B all;
 void add(int i,int j){assert(n<63);edge[n][0]=i;edge[n][1]=j;
 inc[i]|=bit(n);inc[j]|=bit(n);n++;v=max({v,i+1,j+1});}
 void finish(){
  all=bit(n)-1;for(int e=0;e<n;e++)for(int k=0;k<2;k++)sides[e][k]=inc[edge[e][k]]^bit(e);
 }
 int rank(B l)const{
  int p[M];iota(p,p+v,0);int r=0;
  each(e,l){
   int i=edge[e][0],j=edge[e][1];
   while(i!=p[i])i=p[i];
   while(j!=p[j])j=p[j];
   if(i==j)r++;else p[j]=i;
  }
  return r;
 }
 B valid(B l,bool w)const{
  for(int j=w;j<v;j++){
   B m=l&inc[j];
   if(has_single_bit(m))l^=m;
  }
  return l;
 }
};
Graph g;
unordered_map<B,int> memo;
int cost(B t,int target){
 if(!t)return 0;
 auto l=memo.find(t);if(l!=memo.end())return l->second;
 int p=0;B x=bit(0),reached=0;
 while(x){
  B b=0;
  each(i,x)b|=g.inc[i];
  b&=(t&~reached);reached|=b;
  x=0;each(e,b)for(int j:g.edge[e])x|=bit(j);
 }
 if(reached!=t)p+=2+popcount(t^reached)/3;
 int rk=g.rank(t);
 if(rk<target)p+=target-rk;
 if(rk==3&&reached==t){
   // Try splitting the support into three rooted graphs of cycle rank one.
   vector<B> A;
   for(B u=t;u;u=(u-1)&t)if(g.valid(u,true)==u&&g.rank(u)==1)A.push_back(u);
   bool good=false;
   for(int a=0;a<(int)A.size()&&!good;a++)for(int b=a+1;b<(int)A.size()&&!good;b++){
     if((A[a]|A[b])!=t)continue;
     for(int c=b+1;c<(int)A.size();c++){
       if(((A[a]&A[b])|A[c])!=t)continue;
       B u=A[a],v=A[b],w=A[c];
       while(u|v|w){
        B r=g.valid(u,false)&(v|w),s=g.valid(v,false)&(u|w),h=g.valid(w,false)&(u|v);
        if(u==r&&v==s&&w==h)break;
        u=r;v=s;w=h;
       }
       if(!(u|v|w)){good=true;break;}
     }
   }
   if(!good)p+=1;
 }
 if(memo.size()<2000000)memo[t]=p;
 return p;
}
struct Map{B f[M],b[M];
 void add(int i,int j){f[i]|=bit(j);b[j]|=bit(i);}
 void del(int i,int j){f[i]&=~bit(j);b[j]&=~bit(i);}
 int size()const{int n=0;for(int i=0;i<g.n;i++)n+=popcount(f[i]);return n;}
 int peel(bool w){
  B cf=g.all,cb=g.all;
  while(cf||cb){
    B df=0,db=0;
    each(i,cf){
     B x=f[i],z=g.valid(x,w);if(z==x)continue;
     f[i]=z;df|=bit(i);cb|=(x^z);
     each(j,x^z)b[j]^=bit(i);
    }
    cf=df;
    each(j,cb){
     B x=b[j],z=g.valid(x,w);if(z==x)continue;
     b[j]=z;db|=bit(j);cf|=x^z;
     each(i,x^z)f[i]^=bit(j);
    }
    cb=db;
  }
  return size();
 }
 int deficit(int target)const{
   int p=0;for(int i=0;i<g.n;i++)for(auto t:{f[i],b[i]})if(t){
     p+=cost(t,target);
   }
   return p;
 }
 int forced()const{
   int score=0;
   for(int i=0;i<g.n;i++)each(j,f[i]){
     Map t=*this;t.del(i,j);t.peel(true);
     if(!t.f[i])++score;
   }
   return score;
 }
 void print()const{
  cout<<"[";bool sep=false;
  for(int i=0;i<g.n;i++)each(j,f[i]){if(sep)cout<<",";cout<<"["<<i<<","<<j<<"]";sep=true;}cout<<"]"<<endl;
 }
};
mt19937 gen;
inline int rnd(int n){return uint64_t(gen())*n>>32;}
void wheel(int n){
 for(int i=1;i<=n;i++){g.add(0,i);g.add(i,1+i%n);}
}
void graph(string mode,int n){
 if(mode=="k"){for(int i=0;i<n;i++)for(int j=0;j<i;j++)g.add(i,j);}
 if(mode=="w"){wheel(n);}
 if(mode=="b"){for(int i=0;i<n;i++)for(int j=0;j<n;j++)g.add(i,n+j);}
 if(mode=="l"){
    for(int i=0;i<n;i++)for(int j=0;j<=n;j++)g.add(i,n+j);
 }
 if(mode=="x"){
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(j!=i||i==0)g.add(i,n+j);
 }
 if(mode=="q"){
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i<4)g.add(i,n+j);
 }
 if(mode=="s"){
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i<2||j<2)g.add(i,n+j);
 }
 if(mode=="p"){
  for(int i=0;i<n;i++){
   g.add(i,(i+1)%n);g.add(i,n+i);g.add(n+i,n+(i+1)%n);
  }
 }
 if(mode=="r"){
   // ring of trivalent or tetravalent vertices, distinguished root
   for(int i=0;i<n;i++){g.add(i,(i+1)%n);g.add(i,(i+2)%n);}
 }
 if(mode=="t"){
   for(int i=1;i<=n;i++){g.add(0,i);g.add(i,1+i%n);g.add(i,1+i%n);}
 }
 if(mode=="m"){
   for(int i=0;i<n;i++){g.add(i,(i+1)%n);g.add(i,(i+1)%n);}
 }
 g.finish();assert(g.n>0);
}
int main(int argc,char**argv){
 string m=argv[1];int n=atoi(argv[2]),target=atoi(argv[3]),seed=atoi(argv[4]),steps=atoi(argv[5]);int sym=atoi(argv[6]);gen.seed(seed);
 graph(m,n);
 cout<<"[";for(int i=0;i<g.n;i++){if(i)cout<<",";cout<<"["<<g.edge[i][0]<<","<<g.edge[i][1]<<"]";}cout<<"]"<<endl;
 int best=100000000,minp=10000000;
 int cnt=0;
 for(int k=0;k<steps;k++){
   Map cur={};for(int i=0;i<g.n;i++)cur.f[i]=cur.b[i]=g.all;
   int sc=10000000;double wt=0.1+rnd(91)*0.01;
   double penalty=1.0+rnd(100)*.3;
   for(int j=0;j<18000;j++){
    Map beat=cur,tmp=cur;
    int r=1+rnd(2);
    for(int z=0;z<r;z++){
     int i=rnd(g.n),v=rnd(g.n);
     if(rnd(2)==0&&rnd(2)&&tmp.f[i]){
       B l=tmp.f[i];int w=rnd(popcount(l));
       for(int a=0;a<w;a++)l&=l-1;
       v=countr_zero(l);
     }
     if(tmp.f[i]&bit(v)){tmp.del(i,v);if(sym)tmp.del(v,i);}
     else {
       tmp.add(i,v);if(sym)tmp.add(v,i);
       if(!rnd(3)){B l=g.sides[v][rnd(2)];each(t,l){tmp.add(i,t);if(sym)tmp.add(t,i);}}
     }
    }
    int size=tmp.peel(true);if(size<20)continue;
    int p=0;
    Map core=tmp;int c=core.peel(false); if(!c) p=tmp.deficit(target);
    if(c==0&&p<minp){minp=p;cout<<"best "<<p<<" "<<size<<" "<<k<<" "<<j<<endl;tmp.print();}
    int v=round((c?100+3*c:0)+penalty*p-size*wt);
    if(!p&&!c){
     cout<<"pass "<<size<<" "<<tmp.forced()<<endl;tmp.print();return 0;
    }
    double T=(12.*(1.-double(j)/18000)+.1)*(1+0.20*sqrt(penalty));
    if(v<=sc||double(gen())/4294967296.<exp((sc-v)/T)){
      cur=tmp;sc=v;
    }
   }
 }
}
