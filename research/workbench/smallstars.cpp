#define main firstmain
#include <unordered_map>
#include <unordered_set>
#include "top5.cpp"
#undef main
using Word=array<M,4>;
vector<Word> by[11];
struct WordHash {
 size_t operator()(const Word&a)const{return 1UL*a[0]*1932023 ^ (uint64_t(a[1])<<32) ^a[2]*88753^a[3]*336713;}
};
M applysym(M x,const array<int,32>&f){
    M s=0;for(;x;x&=x-1)s|=one(f[countr_zero(x)]);return s;
}
int main(int argc,char **argv){
 init_sym();
 int maxc=argc>1?atoi(argv[1]):7;
 ifstream src("low5.bin",ios::binary);
 M u;
 while(src.read((char*)&u,4)){
    M j=A.shatters(u,2),t=A.shatters(u,3),b=u^A.degree(u,3);
    int h=popcount(j);
    by[h].push_back({u,j,t,b});
 }
 for(int i=1;i<=7;i++)sort(by[i].begin(),by[i].end());
 unordered_set<M> seen;
 set<Word> sol;
 for(int k=1;k<=7;k++)for(auto [x,jx,tx,bx]:by[k]){
    if(seen.count(x))continue;
    auto q=orbit(x); seen.insert(q.begin(),q.end());
    if(!bx&&k<=maxc)sol.insert({k,x,0,0});
    if(2*k>maxc)continue;
    vector<int> stabilizer;
    for(int a=0;a<(int)moves.size();a++)if(applysym(x,moves[a])==x)stabilizer.push_back(a);
    for(int l=k;l<=maxc-k&&l<=7;l++){
       for(auto [y,jy,ty,byd]:by[l]){
          if((tx&ty) || (k==l&&x>y))continue;
          if(A.shatters(x|y,4))continue;
          bool keep=true;
          for(int i:stabilizer)if(applysym(y,moves[i])<y){keep=false;break;}
          if(!keep)continue;
          M need=bx&~y|byd&~x;
          if(!need)sol.insert({k+l,x,y,0});
          if(k+2*l>maxc)continue;
          for(int r=l;r<=maxc-k-l&&r<=7;r++){
             for(auto [z,jz,tz,bz]:by[r]){
                if((need&~z)||(bz&~(x|y))||((tx|ty)&tz)||(l==r&&y>z))continue;
                if(A.shatters(x|y|z,4))continue;
                sol.insert({k+l+r,x,y,z});
             }
          }
       }
    }
 }
 map<array<int,3>,int> counts;
 for(auto a:sol){
    M m=a[1]|a[2]|a[3];
    int j=popcount(A.shatters(m,2));
    counts[{int(a[0]),1+!!a[2]+!!a[3],j}]++;
    cout<<a[0]<<" "<<a[1]<<" "<<a[2]<<" "<<a[3]<<" "<<j<<" "<<popcount(A.shatters(m,3))<<"\n";
 }
 for(auto [p,v]:counts)cerr<<p[0]<<" "<<p[1]<<" "<<p[2]<<" "<<v<<endl;
}
