#define main firstmain
#include "top5.cpp"
#undef main
int main(){
 init_sym();
 auto ms=maximal();
 set<M> uq;
 for(M u:ms){
    int cnt=0;
    for(M m=u;m;m=(m-1)&u){
        if(A.degree(m,3)!=m)continue;
        if(!A.shatters(m,3))continue;
        cnt++;
        if(reduce5(m)!=m)continue;
        uq.insert(m);
    }
    cerr<<u<<" count "<<cnt<<" total "<<uq.size()<<endl;
 }
 set<M> core,seen;
 for(M u:uq){
    if(seen.count(u))continue;
    auto q=orbit(u);
    for(M h:q)if(uq.count(h))seen.insert(h);
    core.insert(*q.begin());
 }
 cerr<<"core "<<core.size()<<endl;
 for(M u:core)cout<<u<<" "<<popcount(u)<<" "<<popcount(A.shatters(u,3))<<' '<<popcount(u^A.degree(u,3))<<"\n";
}
