#define main not_called
#include "ord3.cpp"
#undef main
#include <cassert>
#include "dual.hpp"
vector<Layer> item;
void listsub(M s,M keep){
 if(!s)return;
 item.push_back(metrics(s));assert(item.back().w>0);
 for(M g=s&~keep;g;g&=g-1){M v=flag(countr_zero(g));M a=peel(s^v);if(!(keep&~a))listsub(a,keep);keep|=v;}
}
bool minimum_two(M s){
 int b=(s|s>>8|s>>16)&255;
 for(int i=0;i<8;i++)if(b>>i&1)if(popcount(unsigned(bitadj[i]&b))<2)return false;
 return true;
}
int main(){
 init();int b,t,j,n,d;M s;
 while(cin>>s>>b>>t>>j>>n>>d){
    if(!minimum_two(s))continue;
    item.clear();listsub(s,0);
    cout<<s;
    for(int q=0;q<2;q++){
        if(q)for(auto &l:item)l.t=l.u&~l.d;
        prices={};prices.build(s,item);
        for(int i=0;i<24;i++)if(s>>i&1)cout<<" "<<prices.price[i];
    }
    cout<<"\n";
 }
}
