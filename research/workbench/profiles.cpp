#include "project/search/five_bit_cube.hpp"
#include <map>
using namespace std;
using M=Mask;
const Cube cube;
int main(){
 vector<pair<M,M>> halves;
 for(M a=0;a<65536;a++)if(cube.degree(a,1)==a)halves.emplace_back(a,a^cube.degree(a,2));
 map<array<int,5>,M> reps;
 long long total=0;
 for(auto [a,x]:halves){
    if((a&7)!=7)continue;
    for(auto [b,y]:halves){
       if((x&~b)||(y&~a))continue;
       M s=a|(b<<16);
       if(cube.shattered(s,4))continue;
       total++;
       int d2=0,d3=0;for(M u=s;u;u&=u-1){int k=popcount(cube.adjacent[countr_zero(u)]&s);d2+=k==2;d3+=k==3;}
       int h=popcount(cube.shattered(s,2)),t=popcount(cube.shattered(s,3));
       reps[{h,t,popcount(s),d2,d3}]=s;
    }
 }
 cerr<<total<<endl;
 for(auto [p,m]:reps){for(auto x:p)cout<<x<<" ";cout<<m<<"\n";}
}
