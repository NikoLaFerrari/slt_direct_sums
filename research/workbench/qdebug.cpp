#include "project/search/five_bit_cube.hpp"
#include <cmath>
using namespace std;using M=Mask;
const Cube cube;
struct Layer{M u,d,t,q;int w;};
#include "debug.hpp"
vector<Layer> item;
void listsub(M s,M keep){
 if(!s)return;
 M q=cube.shattered(s,2),d=s^cube.degree(s,3),t=0;
 for(M g=s&~d;g;g&=g-1){int v=countr_zero(g);if(popcount(cube.adjacent[v]&s)==3)t|=bit(v);}
 item.push_back({s,d,t,q,popcount(q)});
 for(M g=s&~keep;g;g&=g-1){
   int v=countr_zero(g);M r=s^bit(v);
   for(;;){M a=cube.degree(r,2);if(a==r)break;r=a;}
   if(!(keep&~r))listsub(r,keep);
   keep|=bit(v);
 }
}
int main(int argc,char**argv){
 int t,j,n,h;M m;int id=0;
 while(cin>>t>>m>>n>>h>>j){
    if(t<atoi(argv[1])||t>atoi(argv[2]))continue;
    if(id++%atoi(argv[4])!=atoi(argv[3]))continue;
    item.clear();listsub(m,0);prices={};prices.build(m,item);
    cout<<t<<" "<<m<<" "<<n<<" "<<h<<" "<<j<<" "<<item.size()<<" "<<4.*prices.sum(m)/scale<<" "<<4.*prices.sum(m)/scale-3*j<<endl;
 }
}
