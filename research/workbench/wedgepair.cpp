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
int n,m,ns,size0,na;
struct Matching{
 int p[1600];int swaps[1600][8];
};
int lists[70][4],proj[1600][2048],act[1600],pm[70];
void input(){
 cin>>size0>>m>>ns>>na;
 n=2*size0;
 assert(n*4<MAX&&ns<=8);
 sl.resize(4*n);
 for(int j=0;j<4*size0;j++){
   int h;cin>>h;for(int u=0;u<h;u++){
    int i;cin>>i;sl[j].push_back(i);sl[j+4*size0].push_back(i+4*size0);
   }
 }
 for(int j=0;j<na;j++)for(int k=0;k<4;k++){cin>>lists[j][k];pm[j]|=1<<lists[j][k];}
 for(int j=0;j<m;j++){
  cin>>act[j];
  for(int i=0;i<256*ns;i++)cin>>proj[j][i];
 }
 assert(cin);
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

int score(const Matching &t,int log=0){
 iota(G,G+nlines,0);fill(alive,alive+n,1);
 fill(cnt,cnt+nlines,0);fill(xr,xr+nlines,0);
 fill(num,num+4*n,1);
 K=1;
 for(int j=0;j<m;j++){
  const int *tau=t.swaps[j];
  int target=t.p[j];
  for(int id=0;id<na;id++){
   int mask=0;for(int q:lists[id])mask|=1<<tau[q];
   for(int q:lists[id]){
    int x=proj[j][ns*pm[id]+q];
    int y=4*size0+proj[target][ns*mask+tau[q]];
    int i=LI[x],k=LI[y];
    unite(G,i,k);
    edge[K]=K+1;endp[K]=x;cnt[i]++;num[x]++;xr[i]^=K++;
    edge[K]=K-1;endp[K]=y;cnt[k]++;num[y]++;xr[k]^=K++;
   }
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

mt19937 rng;
bool okay(const Matching&t,int j){
 int k=0;
 for(int i=0;i<ns;i++)if(act[j]&(1<<i))k|=1<<t.swaps[j][i];
 return (k|act[t.p[j]])!=k;
}
void reroll(Matching&t,int j){
 do{shuffle(t.swaps[j],t.swaps[j]+ns,rng);}while(!okay(t,j));
}
void out(const Matching&t){
 for(int i=0;i<m;i++){
  cout<<t.p[i]<<" ";for(int j=0;j<ns;j++)cout<<t.swaps[i][j];cout<<" ";
 }
 cout<<endl;
}
int main(int argc,char**argv){
 input();pre();rng.seed(atoi(argv[1]));int best=100000;
 for(int r=0;r<atoi(argv[2]);r++){
  Matching t={};
  iota(t.p,t.p+m,0);
  if(r%2==0)shuffle(t.p,t.p+m,rng);
  for(int i=0;i<m;i++){
   iota(t.swaps[i],t.swaps[i]+ns,0);
   if(r%2==0)reroll(t,i);
   else{
    int j=rng()%5;while(!(act[i]&(1<<j)))j=rng()%5;
    swap(t.swaps[i][j],t.swaps[i][5+rng()%(ns-5)]);
   }
  }
  int curr=score(t);cerr<<"initial "<<r<<" "<<curr<<endl;
  int rounds=atoi(argv[3]);
  for(int k=0;k<rounds;k++){
   int a=rng()%m,b=rng()%m;
   int pa=t.p[a],pb=t.p[b],aa[8],bb[8];
   copy(t.swaps[a],t.swaps[a]+ns,aa);copy(t.swaps[b],t.swaps[b]+ns,bb);
   int f0=rng()%10;
   if(f0<3)swap(t.p[a],t.p[b]);
   if(f0==4)reroll(t,a);
   if(f0>4){
     int x=rng()%ns,y=rng()%ns;while(y==x)y=rng()%ns;
     swap(t.swaps[a][x],t.swaps[a][y]);
   }
   if(!okay(t,a))reroll(t,a);if(!okay(t,b))reroll(t,b);
   auto f=score(t);
   if(f<best){
    best=f;cerr<<r<<" "<<k<<" score "<<f<<" ";score(t,1);cerr<<endl;
    cout<<f<<" ";out(t);
   }
   if(!best)return 0;
   double temp=14*exp(-5.*k/rounds);
   if(f<=curr||rng()/4294967296.<exp((curr-f)/temp))curr=f;
   else{
    t.p[a]=pa;t.p[b]=pb;copy(aa,aa+ns,t.swaps[a]);copy(bb,bb+ns,t.swaps[b]);
   }
  }
 }
}
