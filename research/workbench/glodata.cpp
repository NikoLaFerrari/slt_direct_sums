#define main dontmain
#include <unordered_set>
#include "top5.cpp"
#undef main
using S=array<M,3>;
M remap(M u,const array<int,32>&f){M v=0;for(;u;u&=u-1)v|=one(f[countr_zero(u)]);return v;}
int main(){
 init_sym();
 map<M,vector<S>> cases,canon;
 M x,y,z;
 while(cin>>x>>y>>z)cases[x|y|z].push_back({x,y,z});
 for(auto &[u,ps]:cases){
    M key=*orbit(u).begin();
    for(auto &g:moves)if(remap(u,g)==key){
        for(auto p:ps){
            S s{remap(p[0],g),remap(p[1],g),remap(p[2],g)};
            sort(s.begin(),s.end());canon[key].push_back(s);
        }
    }
 }
 long long a=0,b=0,c=0;
 for(auto &[k,ps]:canon){
    sort(ps.begin(),ps.end());ps.erase(unique(ps.begin(),ps.end()),ps.end());
    long long n=ps.size();
    cerr<<k<<" "<<n<<" "<<popcount(k)<<" "<<popcount(A.shatters(k,3))<<" "<<int(3840/orbit(k).size())<<endl;
    for(auto q:ps)cout<<k<<" "<<q[0]<<" "<<q[1]<<" "<<q[2]<<"\n";
    a+=n;b+=n*n;c+=n*n*n;
 }
 cerr<<canon.size()<<" total "<<a<<" "<<b<<" "<<c<<endl;
}
