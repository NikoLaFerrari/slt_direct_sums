#include "project/search/five_bit_cube.hpp"
#include <map>
using namespace std;
using M=Mask;
const Cube cube;
int main(){
 int maxp[11][11]{};M reps[11][11]{};
 vector<pair<M,M>> halves;
 for(M a=0;a<65536;a++)if(cube.degree(a,1)==a)halves.emplace_back(a,a^cube.degree(a,2));
 long long total=0;
 for(auto [a,x]:halves){
    if((a&7)!=7)continue;
    for(auto [b,y]:halves){
       if((x&~b)||(y&~a))continue;
       M s=a|(b<<16);
       if(cube.shattered(s,4))continue;
       total++;
       int p=0;for(M u=s;u;u&=u-1){int k=popcount(cube.adjacent[countr_zero(u)]&s);p+=1<<min(k-2,2);}
       int h=popcount(cube.shattered(s,2)),t=popcount(cube.shattered(s,3));
       if(p>maxp[h][t])maxp[h][t]=p,reps[h][t]=s;
    }
 }
 cerr<<total<<endl;
 for(int j=1;j<=10;j++){cout<<j;for(int t=0;t<=10;t++)cout<<" "<<maxp[j][t];cout<<endl;}
}
