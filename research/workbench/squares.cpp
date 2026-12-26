#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <map>
#include <set>
using namespace std;
using u=uint32_t;
u core[65536], ds[65536];
unsigned A=4,B=4;
bool fail(u x,u y,u z){
  while(x&&y||x&&z||y&&z){
    u xx=core[x&(y|z)], yy=core[y&(x|z)], zz=core[z&(x|y)];
    if(xx==x&&yy==y&&zz==z)return false;
    x=xx;y=yy;z=zz;
  }return true;
}
u row[4]={},col[4]={};
bool fail3(u a, u b, u c,u d, u *cols, unsigned n){
  // each layer = set of (i,k) values 0..2
  u arr[4]={};
  const u lns[]={7,56,448,73,146,292};
  for(unsigned q=0;q<n;q++){
    u m=cols[q];
    arr[q]=((a&m)?1:0)|((b&m)?2:0)|(((a^b)&m)?4:0)|((c&m)?8:0)|((d&m)?16:0)|(((c^d)&m)?32:0)|(((a^c)&m)?64:0)|(((b^d)&m)?128:0);
  }
  for(;;){
    u single=0,all=0;
    for(unsigned q=0;q<n;q++){
      single=(single&~arr[q])|(arr[q]&~all);all|=arr[q];
    }
    if(!all)return true;
    bool changed=false;
    for(unsigned q=0;q<n;q++){
     u r=arr[q]&~single;
     for(auto m:lns)if(has_single_bit(m&r))r&=~m;
     changed|=r!=arr[q];
     arr[q]=r;
    }
    if(!changed)return false;
  }
}
int main(int argc,char**argv){
 if(argc>=3){A=atoi(argv[1]);B=atoi(argv[2]);}
 for(u i=0;i<A;i++)for(u j=0;j<B;j++){
  row[i]|=1u<<(i*B+j);col[j]|=1u<<(i*B+j);
 }
 vector<u>ls,graphs,reps;
 for(u i=0;i<A;i++)ls.push_back(row[i]);for(u j=0;j<B;j++)ls.push_back(col[j]);
 vector<int> used(65536);
 for(u x=1;x<(1u<<(A*B));x++){
  u y=x;
  for(;;){
    u t=y;
    for(auto m:ls)if(has_single_bit(t&m))t&=~m;
    if(t==y)break;
    y=t;
  }
  core[x]=y;
  if(x!=y)continue;
  u z=0;ds[x]=popcount(x);
  while(x&~z){
   u w=(x&~z)&-(x&~z);
   for(;;){
    u t=w;
    for(auto m:ls)if(t&m)t|=x&m;
    if(t==w)break;w=t;
   }
   ds[x]++;z|=w;
  }
  for(auto m:ls)if(m&x)ds[x]--;
  if(ds[x]<=5)graphs.push_back(x);
  if(ds[x]>2||used[x])continue;
  reps.push_back(x);
  array<u,4> p={0,1,2,3},q=p;
  do do{
   u t=0;
   for(u i=0;i<A;i++)for(u j=0;j<B;j++)if((x>>(i*B+j))&1)t|=1u<<(p[i]*B+q[j]);
   used[t]=1;
  }while(next_permutation(q.begin(),q.begin()+B));while(next_permutation(p.begin(),p.begin()+A));
 }
 cout<<"reps "<<reps.size()<<" grids "<<graphs.size()<<endl;
 for(u a:reps){
   vector<u> good;
   u min=ds[a];
   for(u b:graphs)if(ds[b]>=min&&ds[b]+3*min<=9 && fail(a,b,a^b))good.push_back(b);
   long long n=0,count=0,pass=0,full=0;
   for(auto b:good)for(auto c:good){
    if(c>=b||ds[a]+ds[b]+ds[c]+min>9)continue;
    if(!fail(a|b,c,a^c)||!fail(a|c,b,a^b))continue;
    if(ds[a|b]+ds[c]>9||ds[a|c]+ds[b]>9)continue;
    n++;
    for(auto d:graphs){
      if(ds[d]<min||ds[a]+ds[b]+ds[c]+ds[d]>9) continue;
      if(ds[c|d]+ds[a|b]>9||ds[b|d]+ds[a|c]>9)continue;
      if(!fail(a|b,c|d,(a^c)|(b^d))||!fail(a|c,b|d,(a^b)|(c^d)))continue;
      count++;
      if(!fail3(a,b,c,d,row,A)||!fail3(a,b,c,d,col,B))continue;
      full++; if(full<4)cout<<"match "<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<ds[a]+ds[b]+ds[c]+ds[d]<<endl;
    }
   }
   cout<<a<<" "<<good.size()<<" "<<n<<" "<<count<<" "<<full<<endl;
 }
}
