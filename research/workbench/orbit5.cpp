#include <unordered_set>
#define main firstmain
#include "top5.cpp"
#undef main
int main(int argc,char **argv){
 init_sym();
 int tmax=argc>1?atoi(argv[1]):3;
 vector<vector<M>> masks(tmax+1);
 ifstream in("zbits5-26.bin",ios::binary);
 M u;set<M> found;
 while(in.read((char*)&u,4)){
    if(popcount(u)>16+tmax)continue;
    int t=popcount(A.shatters(u,3));
    if(t<=tmax)masks[t].push_back(u);
 }
 for(int t=0;t<=tmax;t++){
   unordered_set<M> have;
   vector<M> rep;
   for(M u:masks[t]){
      if(have.count(u))continue;
      auto q=orbit(u);
      have.insert(q.begin(),q.end());
      rep.push_back(*q.begin());
   }
   sort(rep.begin(),rep.end());cerr<<t<<" orbits "<<rep.size()<<endl;
   for(M u:rep){
      M k=u^A.degree(u,3);
      cout<<t<<" "<<u<<" "<<popcount(u)<<" "<<popcount(k)<<" "<<popcount(A.shatters(u,2))<<"\n";
   }
 }
}
