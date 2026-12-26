#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <bit>
#include <cmath>
#include <random>
#include <string>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
constexpr int mx=8,N=70;
using Perm=array<int,mx>;
int n;
vector<Perm> perms[mx];vector<int> subsets;
int idx[256],start[N][mx];int bit0[N][4];
using Code=array<int,5>;
struct Key{
 int target[N],ahead[N][4];
};
vector<Key> keys[5];
mt19937 rng;
void init(){
 Perm p{};iota(p.begin(),p.end(),0);
 for(int j=0;j<1<<n;j++)if(popcount(unsigned(j))==4){
  int w=0,k=subsets.size();idx[j]=k;subsets.push_back(j);
  for(int x=0;x<n;x++)if(j>>x&1){bit0[k][w]=x;start[k][x]=4*k+w;w++;}
 }
 do{
   bool invol=true;
   for(int i=0;i<n;i++)if(p[p[i]]!=i)invol=false;
   if(!invol)continue;
   for(int i=0;i<5;i++)if(p[i]==i){
    Key d{};
    for(int k=0;k<subsets.size();k++){
     int b=0;
     for(int j:bit0[k])b|=1<<p[j];
     int t=d.target[k]=idx[b];
     for(int j=0;j<4;j++)d.ahead[k][j]=start[t][p[bit0[k][j]]];
    }
    keys[i].push_back(d);perms[i].push_back(p);
   }
 }while(next_permutation(p.begin(),p.begin()+n));
}
int f[4*N],mark[4*N];bool alive[N];int root(int i){int x=i;while(f[x]!=x)x=f[x];while(f[i]!=i){int u=f[i];f[i]=x;i=u;}return x;}
int score(const Code&c,int log=0){
 int t=subsets.size();
 iota(f,f+4*t,0);
 fill(alive,alive+t,true);
 for(int i=0;i<5;i++){
  const Key&d=keys[i][c[i]];
  for(int j=0;j<t;j++){
   if(d.target[j]>j)continue;
   for(int a=0;a<4;a++){
    if((subsets[j]>>i&1)&&bit0[j][a]!=i)continue;int u=root(j*4+a),v=root(d.ahead[j][a]);
    if(u!=v)f[u]=v;
   }
  }
 }
 for(int j=0;j<4*t;j++)f[j]=root(j);
 int rem=t;
 while(rem){
  fill(mark,mark+4*t,0);
  for(int i=0;i<5;i++){
   const Key&d=keys[i][c[i]];
   for(int j=0;j<t;j++)if(alive[j]&&(subsets[j]>>i&1)&&alive[d.target[j]])mark[f[start[j][i]]]=1;
  }
  int last=rem;
  for(int k=0;k<t;k++)if(alive[k]){
   for(int a=4*k;a<4*k+4;a++)if(!mark[f[a]]){alive[k]=false;rem--;break;}
  }
  if(log)cerr<<rem<<" ";
  if(rem==last)break;
 }
 return rem;
}
void print(Code c){
 for(int i=0;i<5;i++){
  cout<<" ";for(int j=0;j<n;j++)cout<<perms[i][c[i]][j];
 }
 cout<<endl;
}
int main(int argc,char **argv){
 n=atoi(argv[1]);assert(n>=6&&n<=8);
 rng.seed(atoi(argv[2]));
 init();int q=perms[0].size();
 cerr<<"choices "<<q<<endl;
 int best=9999,pass=0;
 for(int k=0;k<atoi(argv[3]);k++){
  Code c{};
  for(int j=0;j<5;j++)c[j]=rng()%q;
  int e=score(c);
  if(e<best){
   cerr<<"best "<<k<<" "<<e<<" ";score(c,1);cerr<<endl;
   best=e;
  }
  if(!e){print(c);pass++;if(pass>=1000)break;}
 }
 cerr<<"pass "<<pass<<endl;
}
