#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <unordered_map>
#include <set>
using namespace std;
int A,B;
using M=uint32_t;
vector<M> lines;
vector<int> core,dim;
int rankd(M m){
 vector<int> p(A+B);
 iota(p.begin(),p.end(),0);
 int z=0;
 for(;m;m&=m-1){
  int i=countr_zero(m);
  int a=p[i/B],b=p[A+i%B];
  if(a==b)++z;
  else for(int &v:p)if(v==a)v=b;
 }
 return z;
}
int peel(M m){
 M old;
 do{
  old=m;
  for(M f:lines)if(popcount(m&f)==1)m&=~f;
 }while(old!=m);
 return m;
}
bool ok(M a,M b,M d){
 if(core[a&b])return false;
 if(core[a&d] || core[b&d])return false;
 if(dim[a]+dim[b]+dim[d]>(A-1)*(B-1))return false;
 for(;;){
  M x=core[a&(b|d)],y=core[b&(a|d)],z=core[d&(a|b)];
  if(!(x|y|z))return true;
  if(x==a&&y==b&&z==d)return false;
  a=x;b=y;d=z;
 }
}
int main(int argc,char**argv){
 A=stoi(argv[1]);B=stoi(argv[2]);
 int n=1<<(A*B);
 for(int i=0;i<A;++i)lines.push_back(((1<<B)-1)<<(B*i));
 for(int i=0;i<B;++i){M v=0;for(int j=0;j<A;++j)v|=1<<(B*j+i);lines.push_back(v);}
 core.resize(n);dim.resize(n);
 vector<int> masks;
 for(int i=1;i<n;i++){
  core[i]=peel(i);dim[i]=rankd(i);
  if(core[i]==i)masks.push_back(i);
 }
 vector<vector<int>> nei(n);
 array<long long,32> hist={};
 long long st=0;
 for(int x:masks)for(int y:masks){
  if(y>=x)break;
  if(!ok(x,y,x^y))continue;
  nei[x].push_back(y);nei[y].push_back(x);
  ++hist[dim[x]+dim[y]];++st;
 }
 cout<<"grids "<<masks.size()<<" pairs "<<st<<endl;
 for(int i=0;i<32;i++)if(hist[i])cout<<i<<" "<<hist[i]<<endl;
 vector<bool> seen(n,false);
 int reps=0;
 long long cycles=0,passed=0;
 for(int x:masks){
  if(!nei[x].size()||seen[x])continue;
  reps++;
  vector<int> p(A),q(B);
  iota(p.begin(),p.end(),0);iota(q.begin(),q.end(),0);
  do{ do{
    int y=0;
    for(int i=0;i<A*B;i++)if((x>>i)&1)y|=1<<(p[i/B]*B+q[i%B]);
    seen[y]=true;
   }while(next_permutation(q.begin(),q.end()));
  }while(next_permutation(p.begin(),p.end()));
  for(int y:nei[x])for(int z:nei[x]){
   if(z<=y||core[y&z])continue;
   if(!ok(x|y,z,x^z) || !ok(x|z,y,x^y))continue; // weaker subtensor of full projection
   for(int w:nei[y]){
    if(core[x&w] || !binary_search(nei[z].begin(),nei[z].end(),w))continue;
    ++cycles;
    if(ok(x|y,z|w,(x^z)|(y^w))&&ok(x|z,y|w,(x^y)|(z^w))){
     if(!passed++)cout<<"square "<<x<<" "<<y<<" "<<z<<" "<<w<<endl;
    }
   }
  }
 }
 cout<<"reps "<<reps<<" cycles "<<cycles<<" passed "<<passed<<endl;
}
