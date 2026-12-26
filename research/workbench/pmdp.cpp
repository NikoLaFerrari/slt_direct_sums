#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>
#include <set>
using namespace std;
constexpr int MAX=8,BS=70,M=4*BS;
using Perm=array<int,MAX>;
Perm inv(Perm p){
 Perm q=p;for(int j=0;j<MAX;j++)q[p[j]]=j;return q;
}
Perm id{0,1,2,3,4,5,6,7};
Perm relabel(Perm p,Perm h){
 auto g=inv(h);
 Perm q=id;for(int i=0;i<MAX;i++)q[i]=g[p[h[i]]];return q;
}
struct Step{
 Perm p;
 int type,root,rev;
 int y[M],src[35],tgt[35],foot[35];
 int Ne,Nf;
 bool reduced;
};
int n,m,pairs;
vector<int> subsets;
int idx[256],oi[BS][8],ix[M],bits[BS][4];
vector<Step> choices[5];int ports[5][2],f[M],adj[M];bool active[BS];
vector<Perm> aut,fix[5];
int root(int i){
 int x=i;while(f[x]!=x)x=f[x];
 while(i!=x){int v=f[i];f[i]=x;i=v;}return x;
}
int cyclecode(Perm p,int i,int k){
 // Invariant of the position permutation under simultaneous renaming
 // and reversal of the oriented edge.
 vector<int> classes;
 int seen=0;
 for(int u=0;u<n;u++)if(!(seen>>u&1)){
  int code=0,j=u;
  do{code+=j==i||j==k?256:(j>=5?16:1);seen|=1<<j;j=p[j];}while(j!=u);
  classes.push_back(code);
 }
 sort(classes.begin(),classes.end());
 static map<vector<int>,int> reg;
 return reg.try_emplace(classes,int(reg.size())).first->second;
}
void setup(){
 for(int j=0;j<1<<n;j++)if(popcount(unsigned(j))==4){
  int w=0,k=subsets.size();idx[j]=k;subsets.push_back(j);
  for(int x=0;x<n;x++)if(j>>x&1){
   bits[k][w]=x;oi[k][x]=4*k+w;ix[4*k+w]=x;w++;
  }
 }
 m=5-pairs;
 // Loops come first. Follow them by disjoint oriented pairs.
 for(int i=0;i<5-2*pairs;i++)ports[i][0]=ports[i][1]=i;
 for(int k=0;k<pairs;k++){int i=5-2*pairs+k;ports[i][0]=i+k;ports[i][1]=i+k+1;}
 Perm h=id;
 do{
   bool ok=true;
   for(int j=0;j<5;j++)if(h[j]>=5)ok=false;
   for(int k=0;k<m;k++){
    int u=h[ports[k][0]],v=h[ports[k][1]];
    bool found=false;for(int t=0;t<m;t++)if(min(u,v)==ports[t][0]&&max(u,v)==ports[t][1])found=true;
    if(!found)ok=false;
   }
   if(!ok)continue;
   aut.push_back(h);
   for(int j=0;j<m;j++)if(h[ports[j][0]]==ports[j][0]&&h[ports[j][1]]==ports[j][1])fix[j].push_back(h);
 }while(next_permutation(h.begin(),h.begin()+n));
 Perm p=id;
 do{
  for(int j=0;j<m;j++){
   int u=ports[j][0],v=ports[j][1];
   if(p[u]!=v)continue;
   auto r=inv(p);
   if(u==v&&p>r)continue;
   Step d{};d.p=p;d.root=u;d.rev=v;d.type=cyclecode(p,u,v);
   d.reduced=true;
   if(j==0)for(auto &h:fix[0]){
    auto q=relabel(p,h);
    if(q<p||(u==v&&inv(q)<p)){d.reduced=false;break;}
   }
   d.Ne=subsets.size()*4;
   for(int k=0;k<subsets.size();k++){
    int b=0;
    for(int q:bits[k])b|=1<<p[q];
    int i=idx[b];
    for(int a=0;a<4;a++){
     int l=4*k+a,g=oi[i][p[ix[l]]];
     d.y[l]=(subsets[k]>>u&1)&&ix[l]!=u?l:g;
    }
    if(subsets[k]>>u&1){
     d.src[d.Nf]=k;d.tgt[d.Nf]=i;d.foot[d.Nf]=oi[k][u];d.Nf++;
    }
   }
   choices[j].push_back(d);
  }
 }while(next_permutation(p.begin(),p.begin()+n));
}
using Config=array<const Step*,5>;
int score(const Config&c,int depth){
 const int t=subsets.size();
 iota(f,f+4*t,0);
 fill(active,active+t,true);
 for(int j=0;j<depth;j++){
  const auto& d=*c[j];
  for(int i=0;i<4*t;i++){
   int x=d.y[i];
   if(x!=i){
    int u=root(i),v=root(x);if(u!=v)f[u]=v;
   }
  }
 }
 for(int j=0;j<4*t;j++)f[j]=root(j);
 int rem=t;
 while(rem){
  fill(adj,adj+4*t,0);
  for(int i=0;i<depth;i++){
   const Step&d=*c[i];
   for(int j=0;j<d.Nf;j++)if(active[d.src[j]]&&active[d.tgt[j]])adj[f[d.foot[j]]]=1;
  }
  int last=rem;
  for(int k=0;k<t;k++)if(active[k]){
   if(!adj[f[4*k]]||!adj[f[4*k+1]]||!adj[f[4*k+2]]||!adj[f[4*k+3]]){active[k]=false;rem--;}
  }
  if(rem==last)break;
 }
 return rem;
}
long long tested=0,passed=0,early=0;
void print(const Config&c){
 for(int i=0;i<m;i++){
  const Step&d=*c[i];
  cout<<d.root;
  for(int x=0;x<n;x++)cout<<d.p[x];cout<<' ';
 }
 cout<<"\n";
}
void rec(Config &c,int j){
 if(j==m){
  tested++;
  if(!score(c,m)){passed++;print(c);}
  return;
 }
 if(j&&ports[j][0]>=4&&score(c,j)){early++;return;}
 for(auto& d:choices[j]){
  if((!j&&!d.reduced)||(j&&((d.root==d.rev)==(c[j-1]->root==c[j-1]->rev))&&d.type<c[j-1]->type))continue;
  c[j]=&d;rec(c,j+1);
 }
}
int main(int argc,char**argv){
 n=atoi(argv[1]);pairs=atoi(argv[2]);
 setup();
 Config c{};
 cerr<<"n="<<n<<" pairs="<<pairs<<" choices";for(int j=0;j<m;j++)cerr<<" "<<choices[j].size();cerr<<endl;
 if(argc>3){
  mt19937 rng(atoi(argv[4]));
  int cnt[6]{},uniq[6]{};
  for(int t=0;t<atoi(argv[3]);t++){
   for(int j=0;j<m;j++)c[j]=&choices[j][rng()%choices[j].size()];
   for(int k=1;k<=m;k++){
    if(!score(c,k))cnt[k]++;
    else break;
   }
  }
  for(int k=1;k<=m;k++)cerr<<" "<<cnt[k];cerr<<"\n";
 }
}