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
int n,m,arity;
void input(){
 cin>>n>>m>>arity;assert(n*4<MAX);
 sl.resize(4*n);
 for(auto &l:sl){int s;cin>>s;l.resize(s);for(int&v:l)cin>>v;}
 opts.resize(arity*m);
 for(auto &r:opts){int s;cin>>s;r.resize(s);for(auto&[x,y]:r)cin>>x>>y;}
}

// Line nodes have coloured incidences (one per possible value of the fourth
// coordinate) and marked values (active row types). Port edges identify
// values. First discard unmarked leaves, then reject monochromatic components.
constexpr int BMAX=160000;
int head0[MAX],prevp[BMAX],endp[BMAX],edge[BMAX],cnt[MAX],xr[MAX],col[MAX],num[MAX];
int nz[MAX],root[MAX],base[MAX],nx0[MAX],nmark[MAX],mark0[MAX],rowlist[MAX];
int q1[MAX*4],q2[MAX*2],q3[MAX*4],l1,l2,l3,h1,h2,h3;
int K,nlines;
int LI[MAX],card[MAX],start[MAX],endrow[MAX];
void pre(){
 nlines=0;
 for(int i=0;i<4*n;i++){
   int u=i;for(int z:sl[i])u=min(u,z);
   if(u==i)LI[i]=nlines++;
   else LI[i]=LI[u];
 }
}
void drop(int id){
 int l=LI[id],r=base[id];
 if(!--num[id]){
   if(--col[l]==1&&!--nz[r])q2[l2++]=r;
 }
}
void removeport(int e){
 if(edge[e]<0)return;
 int d=edge[e];edge[d]=-1;edge[e]=-1;
 for(int t=0;t<(e==d?1:2);t++){
  int x=t?d:e,j=endp[x],l=LI[j];
  drop(j);xr[l]^=x;
  if(--cnt[l]==1&&!nmark[l])q1[l1++]=l;
 }
}
int score(const vector<int>&t,int log=0){
 iota(G,G+nlines,0);fill(alive,alive+n,1);
 fill(cnt,cnt+nlines,0);fill(xr,xr+nlines,0);
 fill(num,num+4*n,1);
 K=1;
 for(int j=0;j<m;j++)for(auto [x,y]:opts[arity*j+t[j]]){
  int i=LI[x],k=LI[y];
  unite(G,i,k);
  edge[K]=x==y?K:K+1;endp[K]=x;cnt[i]++;num[x]++;xr[i]^=K++;
  if(x!=y){
   edge[K]=K-1;endp[K]=y;cnt[k]++;num[y]++;xr[k]^=K++;
  }
 }
 fill(col,col+nlines,0);fill(nz,nz+nlines,0);fill(head0,head0+nlines,-1);
 l1=l2=l3=h1=h2=h3=0;
 for(int j=0;j<4*n;j++){
  int l=LI[j],r=find(G,l);base[j]=r;
  if(++col[l]==2)nz[r]++;
  nx0[j]=head0[r];head0[r]=j;
 }
 for(int i=0;i<nlines;i++){
  nmark[i]=col[i];if(G[i]==i&&!nz[i])q2[l2++]=i;
 }
 int tot=n;
 while(h1<l1||h2<l2){
  if(h1<l1){
   int l=q1[h1++];
   if(cnt[l]==1&&!nmark[l])removeport(xr[l]);
  }else{
   int r=q2[h2++];
   for(int a=head0[r];a>=0;a=nx0[a]){
    int j=a/4;if(!alive[j])continue;
    alive[j]=0;tot--;
    for(int k=4*j;k<4*j+4;k++){
     drop(k);
     int l=LI[k];
     if(--nmark[l]==0&&cnt[l]==1)q1[l1++]=l;
    }
   }
  }
 }
 if(log)cerr<<tot<<" left, "<<l1<<" leaves, "<<l2<<" lines";
 return tot;
}
int main(int argc,char**argv){
 input();pre();mt19937 rng(atoi(argv[1]));int best=100000;
 for(int r=0;r<atoi(argv[2]);r++){
  vector<int> t(m);for(int&v:t)v=rng()%arity;
  if(argc>=5&&r==0){
   string q=argv[4];assert(q.size()==m);for(int i=0;i<m;i++)t[i]=q[i]-48;
  }
  int curr=score(t);
  if(!r)cerr<<"initial "<<curr<<endl;
  int rounds=atoi(argv[3]);
  for(int k=0;k<rounds;k++){
   int j=rng()%m,v=t[j];t[j]=(v+1+rng()%(arity-1))%arity;
   auto f=score(t);
   if(f<best){
    best=f;cerr<<r<<" "<<k<<" score "<<f<<" ";score(t,1);cerr<<endl;
    cout<<f<<" ";for(int value:t)cout<<char(48+value);cout<<endl;
   }
   if(!best)return 0;
   double temp=35*exp(-5.*k/rounds);
   if(f<=curr||rng()/4294967296.<exp((curr-f)/temp))curr=f;else t[j]=v;
  }
 }
}
