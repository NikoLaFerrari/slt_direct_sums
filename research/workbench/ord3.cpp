#include <bits/stdc++.h>
using namespace std;
using M=uint32_t;
using Mask=M;
constexpr int B=3, F=8, all=255, rows=24;
int sh[256][4]{};
int adj[24][4];int bitadj[8];
M flag(int i){return 1u<<i;}
vector<array<int,24>> sym;
void init(){
 for(int i=0;i<8;i++)for(int j=0;j<3;j++)bitadj[i]|=flag(i^(1<<j));
 for(M a=0;a<256;a++){
   int idx[4]{};
   for(unsigned g=1;g<8;g++){
      int p=popcount(g);M r=0;
      for(M s=a;s;s&=s-1)r|=flag(countr_zero(s)&g);
      if(popcount(r)==1<<p)sh[a][p]|=1<<idx[p];
      idx[p]++;
   }
 }
 for(int i=0;i<24;i++){
   for(int j=0;j<3;j++)adj[i][j]=flag(i^(1<<j));
   for(int a=0;a<3;a++)if(i/8!=a)adj[i][3]|=flag(i%8+8*a);
 }
 array<int,3> p={0,1,2};
 do{for(int flip=0;flip<8;flip++)for(int swap=0;swap<2;swap++){
     array<int,24> g{};
     for(int i=0;i<24;i++){int j=i/8;int c=flip;for(int l=0;l<3;l++)if(i>>l&1)c^=1<<p[l];g[i]=c+8*(j<2?j^swap:j);}
     sym.push_back(g);
 }}while(next_permutation(p.begin(),p.end()));
}
int degree(int i,M s){
 int n=0;for(auto u:adj[i])n+=bool(u&s);return n;
}
M peel(M s){
 for(;;){
   M a=s;
   for(M t=s;t;t&=t-1){int i=countr_zero(t);if((i<16&&!(adj[i][3]&s))||degree(i,s)<2)a&=~flag(i);}
   if(a==s)return s;
   s=a;
 }
}
M image(M s,const array<int,24>&g){
 M v=0;for(;s;s&=s-1)v|=flag(g[countr_zero(s)]);
 return v;
}
// Encode a mixed pair by the unordered pair of A-labels and the bit.
// A dimension two uses all three flags.
struct Layer{M u,d,t,q,p;int w,tb,tm;};
Layer metrics(M s){
 int a=s&255,b=s>>8&255,c=s>>16;
 M q=sh[a|b|c][2],p=sh[a|b|c][3];int w=popcount(q),tb=p,tm=0;
 int x[3]={a,b,c};
 for(int h=1;h<=2;h++){
   M mask=0;int shift=0,r=0;
   for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){mask|=(sh[x[i]][h]&sh[x[j]][h])<<shift;shift+=3;}
   r=popcount(mask)-popcount(unsigned(sh[a][h]&sh[b][h]&sh[c][h]));
   if(h==1)q|=mask<<3,w+=r;
   else p|=mask<<1,tm=r;
 }
 M d=0,t=0;
 for(M g=s;g;g&=g-1){int v=countr_zero(g),z=degree(v,s);if(z==2)d|=flag(v);if(z==3)t|=flag(v);}
 return {s,d,t,q,p,w,tb,tm};
}
bool valid(M s){
 M a=s&255,b=s>>8&255,c=s>>16;
 return (sh[a][3]+sh[b][3]+sh[c][3]<=1)&&peel(s)==s;
}
bool possible(M s){
 auto l=metrics(s);
 for(int k=2;k<=3;k++){
   M need=l.d|(k==2?0:l.t);
   if(!need)continue;
   M p=k==2?l.q:l.p;
   for(M m=p;m;m&=m-1){
      int idx=countr_zero(m),z=idx-(k==2?3:1);
      int g=(k==2?((int[]){3,5,6})[idx%3]:7);
      vector<int> levels={0,1,2};
      if(z>=0){
        levels.erase(levels.begin()+(2-z/3));
        g=k==2?1<<(z%3):((int[]){3,5,6})[z%3];
      }
      M missing=need;
      for(int pat=0;pat<8;pat++)if(!(pat&~g)){
        M v=0;for(int i=0;i<8;i++)if((i&g)==pat)v|=flag(i);
        if(z<0)missing&=~peel(s&~(v*0x010101u));
        else for(int i:levels)missing&=~peel(s&~(v<<(i*8)));
      }
      if(missing)return false;
   }
 }
 return true;
}
int main(){
 init();
 long long count=0,orbits=0,pass=0;
 set<M> reps;
 for(int a=0;a<=255;a++)for(int b=a;b<=255;b++){
    int forced=a^b;
    for(int c=forced;c<=255;c=(c+1)|forced){
       M s=a+(b<<8)+(c<<16);if(!s||!valid(s))continue;
       count++;
       bool canon=true;for(auto &g:sym){M v=image(s,g);if((v&255)>(v>>8&255))continue;if(v<s){canon=false;break;}}
       if(!canon)continue;
       orbits++;if(!possible(s))continue;
       auto l=metrics(s);pass++;
       cout<<s<<" "<<l.tb<<" "<<l.tm<<" "<<l.w<<" "<<popcount(s)<<" "<<popcount(l.d)<<"\n";
    }
 }
 cerr<<count<<" "<<orbits<<" "<<pass<<endl;
}
