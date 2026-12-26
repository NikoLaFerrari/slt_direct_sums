#include <cassert>
#define main none
#include "ord3.cpp"
#undef main
#include "dual.hpp"
vector<Layer> item;
void listsub(M s,M keep){
 if(!s)return;
 item.push_back(metrics(s));assert(item.back().w>0);
 for(M g=s&~keep;g;g&=g-1){M v=flag(countr_zero(g));M a=peel(s^v);if(!(keep&~a))listsub(a,keep);keep|=v;}
}
int main(){
 init();int b,t,j,n,d;M s;
 while(cin>>s>>b>>t>>j>>n>>d){
   item.clear();listsub(s,0);for(auto &l:item){l.d=l.u;l.t=0;}prices={};prices.build(s,item);
   cout<<s<<" "<<b<<" "<<t<<" "<<j<<" "<<n<<" "<<d<<" "<<item.size()<<" "<<4.*prices.sum(s)/scale<<" "<<4.*prices.sum(s)/scale-3*j+6*b+2*t<<endl;
 }
}
