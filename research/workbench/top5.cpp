#define NOCOMPUTE
#include "tag3bits.cpp"
vector<array<int,32>> moves;
void init_sym(){
 array<int,5> p={0,1,2,3,4};
 do{
   for(int z=0;z<32;z++){
     array<int,32> f;
     for(int i=0;i<32;i++){
       f[i]=z;
       for(int j=0;j<5;j++)if(i>>j&1)f[i]^=1<<p[j];
     }
     moves.push_back(f);
   }
 }while(next_permutation(p.begin(),p.end()));
}
set<M> orbit(M m){
 set<M> q;
 for(auto &f:moves){
    M t=0;
    for(M h=m;h;h&=h-1)t|=one(f[countr_zero(h)]);
    q.insert(t);
 }
 return q;
}
Shape A(5);
M reduce5(M u){
 for(;;){
   M v=A.prune(u,3),three=0,four=0;
   for(M s=v;s;s&=s-1){
      int j=countr_zero(s);
      if(popcount(A.nb[j]&v)==3)three|=one(j);
      if(popcount(A.nb[j]&v)==4)four|=one(j);
   }
   if(three)v&=~(A.forced(v,2)&three);
   if(four)v&=~(A.forced(v,3)&four);
   if(v==u)return u;
   u=v;
 }
}
void gen(set<M> &out,M h,int j){
 if(j==5){out.insert(~h);return;}
 for(int x=0;x<32;x++)if(!(x>>j&1))gen(out,h|one(x)|one(x|(1<<j)),j+1);
}
vector<M> maximal(){
 set<M> base;
 gen(base,3,1);
 set<M> key,seen;
 for(M u:base){
    if(seen.count(u))continue;
    auto q=orbit(u);seen.insert(q.begin(),q.end());
    bool maximal=true;
    for(M s=~u;s;s&=s-1)if(!A.shatters(u|(s&-s),4)){maximal=false;break;}
    if(!maximal)continue;
    M v=A.prune(u,3);
    if(v)key.insert(*orbit(v).begin());
 }
 return vector<M>(key.begin(),key.end());
}
int main(){
 init_sym();
 auto ms=maximal();
 cerr<<"cores "<<ms.size()<<endl;
 auto small=orbit(38761302),big=orbit(38761303);
 int j=0;set<M> key;
 ofstream out("cores5.txt");
 for(M u:ms){
    int r1=0,r2=0;
    M v=reduce5(u);
    for(M x:small)if((x&v)==x)r1++;
    for(M x:big)if((x&v)==x)r2++;
    cout<<j++<<' '<<u<<' '<<popcount(u)<<' '<<popcount(v)<<' '<<r1<<' '<<r2<<' '<<popcount(A.shatters(v,3))<<endl;
    if(v)key.insert(*orbit(v).begin());
 }
 for(M v:key)out<<v<<'\n';
}
