#include <cstdlib>
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <random>
#include <cstring>
#include <utility>
#include <cmath>
using namespace std;
mt19937 gen;
constexpr int N=200;
int k,n,s;
using E=pair<int,int>;
struct graph{
 E edges[N*N];
 bool adj[N][N];
 int count=0;
 void add(int i,int j){edges[count++]={i,j};adj[i][j]=adj[j][i]=true;}
 void start(){
    memset(adj,0,sizeof(adj));count=0;
    for(int h=0;h<3;h++)for(int i=0;i<n;++i)for(int j=0;j<k;j++)
        add(h*n+i,((h+1)%3)*n+(i+j)%n);
 }
 void change(){
    for(int tries=0;tries<300;tries++){
      int i=gen()%count,j=gen()%count;
      auto [a,b]=edges[i];auto [c,d]=edges[j];
      if(gen()%2)swap(c,d);
      if(a/n==c/n||b/n==d/n||adj[a][c]||adj[b][d])continue;
      adj[a][b]=adj[b][a]=adj[c][d]=adj[d][c]=false;
      adj[a][c]=adj[c][a]=adj[b][d]=adj[d][b]=true;
      edges[i]={a,c};edges[j]={b,d};return;
    }
 }
 int peel(int h)const{
   int deg[2*N]{},adj2[2*N][N],Q[N*2];int m=3*n;
   auto connect=[&](int a,int b){adj2[a][deg[a]++]=b;adj2[b][deg[b]++]=a;};
   for(int a=h*n;a<(h+1)*n;a++)connect(a,m+a%n);
   for(int i=0;i<count;i++){
      auto [a,b]=edges[i];
      if(b/n==h)swap(a,b);
      if(a/n==h&&b/n==(h+1)%3)a=m+a%n;
      connect(a,b);
   }
   int q=0;
   for(int i=0;i<4*n;i++)if(deg[i]<=k)Q[q++]=i;
   int remaining[2*N]{};
   copy(deg,deg+4*n,remaining);
   for(int i=0;i<q;i++){
     int p=Q[i];
     for(int j=0;j<deg[p];j++)if(--remaining[adj2[p][j]]==k)Q[q++]=adj2[p][j];
   }
   return q;
 }
 int score()const{return peel(0)+peel(1)+peel(2);}
};
int main(int argc,char**argv){
 k=atoi(argv[1]);n=atoi(argv[2]);s=atoi(argv[3]);gen.seed(s);
 assert(n>k&&n*3<N);int best=0;
 graph f{},g{};f.start();
 for(int r=0;r<40;r++){
    for(int i=0;i<30*n;i++)f.change();int current=f.score();
    for(int step=0;step<15000;step++){
       g=f;g.change();int sc=g.score();
       if(sc>best){
         best=sc;fprintf(stderr,"%d %d %d %d %d / %d\n",r,step,g.peel(0),g.peel(1),g.peel(2),4*n);
         if(best==12*n){
           printf("%d %d\n",k,n);
           for(int i=0;i<g.count;i++)printf("%d %d\n",g.edges[i].first,g.edges[i].second);
           return 0;
         }
       }
       if(sc>=current||uniform_real_distribution<double>(0,1)(gen)<exp((sc-current)/(0.1+2*exp(-step/3500.0))))f=g,current=sc;
    }
 }
}
