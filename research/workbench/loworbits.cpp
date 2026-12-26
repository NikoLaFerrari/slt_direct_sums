#define main firstmain
#include <unordered_set>
#include "top5.cpp"
#undef main
int main(int argc,char **argv){
 init_sym();
 int jmax=argc>1?atoi(argv[1]):5;
 ifstream in("low5.bin",ios::binary);
 M u;unordered_set<M> have;set<M> picked;
 while(in.read((char*)&u,4)){
    if(have.count(u))continue;
    int j=popcount(A.shatters(u,2));
    if(j>jmax)continue;
    auto q=orbit(u);
    have.insert(q.begin(),q.end());
    if(A.forced(u,3)&(u^A.degree(u,3)))continue;
    picked.insert(*q.begin());
 }
 for(M v:picked)cout<<popcount(A.shatters(v,2))<<" "<<v<<" "<<popcount(v)<<" "<<popcount(A.shatters(v,3))<<"\n";
}
