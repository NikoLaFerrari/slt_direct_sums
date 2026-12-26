#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using m=uint32_t;
constexpr m N=1<<16;
m cut[N],rm[4],cm[4];
vector<m> g,zs;
bool seen[N];
struct Pair { m l,r;};
vector<Pair> allowed[N];
void init(){
 for(int i=0;i<4;i++) for(int j=0;j<4;j++) rm[i]|=1<<(4*i+j),cm[i]|=1<<(4*j+i);
 // compute by deleting leaves (recurrence in smaller masks)
 for(m z=1;z<N;z++){
   m drop=0;
   for(int a=0;a<4;a++){
    if(popcount(z&rm[a])==1)drop|=z&rm[a];
    if(popcount(z&cm[a])==1)drop|=z&cm[a];
   }
   if(drop)cut[z]=cut[z^drop];
   else{
    cut[z]=z;g.push_back(z);
    if(seen[z])continue;
    zs.push_back(z);seen[z]=true;
    array<int,4> p{0,1,2,3},q=p;
    do{
     do{
      m r=0;
      for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(z&(1<<(4*a+b)))r|=1<<(4*p[a]+q[b]);
      seen[r]=true;
     }while(next_permutation(q.begin(),q.end()));
    }while(next_permutation(p.begin(),p.end()));
   }
 }
}
bool clear(m x,m y,m z){
 for(;;){
   if(!(x|y|z))return true;
   m r=x|y|z;
   m f=cut[x&(y|z)],g=cut[y&(x|z)],h=cut[z&(x|y)];
   if(f==x&&g==y&&h==z)return false;
   x=f;y=g;z=h;
 }
}
long long n1,n2,n3,ns=0;
int main(){
 init();
 cout<<"graphs "<<g.size()<<" orbits "<<zs.size()<<endl;
 for(m z:zs){
  vector<m> sub;
  for(m x:g) if((x|z)==z) sub.push_back(x);
  vector<Pair> qs;
  for(m x:sub)for(m y:sub) if(x<y&&(x|y)==z&&clear(x,y,x^y))qs.push_back({x,y});
  if(qs.empty())continue;
  cout<<"union "<<z<<" valid "<<qs.size()<<flush;
  n1+=qs.size();
  long long k=0,h=0;
  for(auto [a,b]:qs)for(auto [c,d]:qs){
   if(a>c||(a==c&&b>d))continue;
   m p=cut[a&c],q=cut[a&d],r=cut[b&c],s=cut[b&d];
   if(!p||!q||!r||!s||(p|q)!=a||(r|s)!=b||(p|r)!=c||(q|s)!=d)continue;
   k++;
   if(!clear(a,b,(p^r)|(q^s))||!clear(c,d,(p^q)|(r^s)))continue;
   ++h;
   cerr<<p<<" "<<q<<" "<<r<<" "<<s<<endl;
  }
  cout<<" valid squares "<<k<<" remain "<<h<<endl;n2+=k;n3+=h;
 }
 cout<<"total "<<n1<<" "<<n2<<" "<<n3<<endl;
}
