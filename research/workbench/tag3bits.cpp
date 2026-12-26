#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <bit>
#include <cassert>
#include <map>
#include <set>
#include <cstdint>
#include <cstring>
#include <chrono>
#include <tuple>
using namespace std;
using M=uint32_t;
M one(int i){return M(1)<<i;}
struct Shape {
 int n,L;
 M low[5]={},nb[32]={};M all;
 vector<M> combs[6];
 vector<vector<M>> masks[6];  // all subcubes with fixed k coordinates
 Shape(int t):n(t),L(1<<n),all(n==5?~M(0):one(L)-1){
    for(int i=0;i<n;i++)for(int j=0;j<L;j++){
        if(!(j>>i&1))low[i]|=one(j);
        nb[j]|=one(j^(1<<i));
    }
    for(M u=1;u<M(L);u++){
        int r=popcount(u);
        combs[r].push_back(u);
        vector<M> q;
        for(M k=u;;k=(k-1)&u){
            M v=0;
            for(M i=0;i<M(L);i++)if((i&u)==k)v|=one(i);
            q.push_back(v);
            if(!k)break;
        }
        masks[r].push_back(q);
    }
 }
 M neighbor(M m,int i)const{return ((m&low[i])<<(1<<i))|((m&~low[i])>>(1<<i));}
 M degree(M m,int d)const{
   M a=0,b=0,c=0;
   for(int i=0;i<n;i++){
      M h=neighbor(m,i);
      c|=b&h;b|=a&h;a|=h;
   }
   return m&(d==1?a:(d==2?b:c));
 }
 M prune(M m,int d=2)const{
    for(;;){
        M s=degree(m,d);
        if(s==m)return s;
        m=s;
    }
 }
 M shatters(M m,int r)const{
     M out=0;int b=0;
     for(auto &q:masks[r]){
        bool good=true;
        for(auto f:q)if(!(f&m)){good=false;break;}
        if(good)out|=one(b);
        b++;
     }
     return out;
 }
 M forced(M m,int r,int lower=2)const{
    M out=0;
    for(auto &q:masks[r]){
       M v=0;
       for(M f:q){
          v|=prune(m&~f,lower);
          if(v==m)break;
       }
       out|=m&~v;
    }
    return out;
 }
 void summary(int cap){
   int h=L/2;
   vector<pair<M,M>> halves[17];
   for(M m=0;m<one(h);m++){
      if(degree(m,1)!=m)continue;
      M miss=m^degree(m,2);
      halves[popcount(m)].push_back({m,miss});
   }
   for(int i=0;i<=h;i++)cerr<<halves[i].size()<<' ';cerr<<endl;
   long long check=0,all2=0,v3=0,legal=0;
   map<array<int,4>,long long> dist;long long nonzero[11]={},tot[11]={};
   M example[11]={};
   ofstream out("zbits"+to_string(n)+"-"+to_string(cap)+".bin",ios::binary);
   for(int a=0;a<=h;a++)for(int b=a;b<=h&&a+b<=cap;b++){
     if(a+b<4)continue;
     for(auto [m,c]:halves[a])for(auto [l,d]:halves[b]){
       check++;
       if((c&~l)||(d&~m))continue;
       all2++;
       M u=m|(l<<h);
       if(shatters(u,4))continue;
       int z=popcount(shatters(u,3));
       v3++;tot[z]++;
       M need=u^degree(u,3);
       if(need&&(forced(u,2)&need))continue;
       M need3=0;
       for(M t=u;t;t&=t-1){int i=countr_zero(t);if(popcount(nb[i]&u)<=3)need3|=one(i);}
       if(z&&need3&&(forced(u,3)&need3))continue;
       legal++;nonzero[z]++;
       if(!example[z])example[z]=u;
       dist[{z,a+b,popcount(need),popcount(shatters(u,2))}]++;
       out.write((char*)&u,4);
     }
   }
   cout<<n<<" checked "<<check<<" mindeg2 "<<all2<<" vc3 "<<v3<<" survive "<<legal<<endl;
   for(int i=0;i<11;i++)if(tot[i])cout<<i<<' '<<tot[i]<<' '<<nonzero[i]<<' '<<example[i]<<endl;
   for(auto &[key,c]:dist)if(key[0]<2)cout<<"shape "<<key[0]<<' '<<key[1]<<' '<<key[2]<<' '<<key[3]<<' '<<c<<'\n';
 }
};
#ifndef NOCOMPUTE
int main(int argc,char **argv){
 auto t=chrono::steady_clock::now();
 Shape q(atoi(argv[1]));q.summary(atoi(argv[2]));
 cerr<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
#endif
