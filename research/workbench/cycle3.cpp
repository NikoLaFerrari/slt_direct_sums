#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdio>
using namespace std;
constexpr int r=3, t=3, m=2*r+1, n=25*t;
using Row=array<int,m>;
using Mat=array<Row,r>;
int edge[6][2]={{0,1},{0,2},{1,3},{2,3},{1,2},{1,3}};
int col[3][4]={{0,1,2,3},{0,3,4,5},{1,2,4,5}};
int states,rep[m][n],acts[n],cnt[n*n*n];
vector<Row> F;
void init(){
 for(int i=0;i<t;i++){
 Row row{}; row[0]=i; F.push_back(row);
 for(int z=0;z<3;z++)for(int e:col[z])for(int x:edge[e]){
 row[0]=z==0?t+i:(i+z-1)%t; row[i*2+1]=1+e; row[i*2+2]=x; F.push_back(row);
 }}
 assert(F.size()==n);
 for(int p=0;p<m;p++)for(int i=0;i<n;i++){
 rep[p][i]=i;
 Row a=F[i]; a[p]=0;
 for(int h=0;h<n;h++)if(h!=i){Row b=F[h]; b[p]=0; if(a==b){rep[p][i]=min(h,i); acts[i]|=1<<p;break;}}
 }
}
struct Triple {unsigned char a,b,c;};
vector<Triple> live;
int test(Mat A,bool verbose=false){
 int moves[r][n];
 for(int j=0;j<r;j++)for(int i=0;i<n;i++){
 int mask=0;for(int p=0;p<m;p++)if((acts[i]>>A[j][p])&1)mask|=1<<p;
 moves[j][i]=mask;
 }
 live.clear();
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
 int a=moves[0][i], b=moves[1][j], u=a|b;
 if(__builtin_popcount(u)<5)continue;
 for(int k=0;k<n;k++){
 int c=moves[2][k];
 if((u|c)==127 && __builtin_popcount(a|c)>=5 && __builtin_popcount(b|c)>=5)
 live.push_back({(unsigned char)i,(unsigned char)j,(unsigned char)k});
 }}
 if(verbose)printf("start %zu\n",live.size());
 for(;;){
 int prev=live.size();
 for(int p=0;p<m;p++){
 auto key=[&](Triple w){return rep[A[0][p]][w.a]+n*(rep[A[1][p]][w.b]+n*rep[A[2][p]][w.c]);};
 for(auto w:live) ++cnt[key(w)];
 int l=0;
 for(auto w:live)if(cnt[key(w)]>=2)live[l++]=w;
 // Reset touched keys. Singleton keys must also be reset.
 live.resize(l);
 fill(cnt,cnt+n*n*n,0);
 }
 if(verbose)printf("%zu ",live.size());
 if(live.size()==prev)break;
 }
 if(verbose)printf("\n");
 return live.size();
}
int main(){
 init();
 for(int mask=0;mask<8;mask++){
 Mat A;
 for(int j=0;j<r;j++){
 A[j][t+j]=0;
 for(int i=0;i<t;i++){
 A[j][i]=1+2*i;
 A[j][i==j?6:t+((mask>>j)&1?i:3-i-j)]=2+i*2;
 }}
 int s=test(A,true);
 if(s){
 for(auto row:A){for(int x:row)printf("%d ",x);puts("");}
 printf("mask %d: %d\n",mask,s);}
 }
}
