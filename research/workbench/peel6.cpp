#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <unordered_set>
#include <vector>
#include <chrono>
#include <ranges>
using namespace std;
using M=uint64_t;
inline M bit(int i){return M(1)<<i;}
struct Cube {
    M low[6]{},nb[64]{};
    array<array<M,8>,20> t;
    array<array<M,16>,15> q;
    Cube(){
        for(int i=0;i<6;i++)for(int x=0;x<64;x++){
            nb[x]|=bit(x^(1<<i));
            if(!(x>>i&1))low[i]|=bit(x);
        }
        int a=0,b=0;
        for(int s=0;s<64;s++){
            int d=popcount(unsigned(s));
            if(d!=3&&d!=4)continue;
            int k=0;
            for(int y=0;y<64;y++)if((y&~s)==0){
                M f=0;for(int x=0;x<64;x++)if((x&s)==y)f|=bit(x);
                if(d==3)t[a][k]=f;else q[b][k]=f;
                k++;
            }
            if(d==3)a++;else b++;
        }
    }
    template<int D=3>
    M degree(M u){
        M a=0,b=0,c=0,d=0;
        for(int i=0;i<6;i++){
            int h=1<<i;
            M cur=(u&low[i])<<h|(u&~low[i])>>h;
            d|=c&cur;c|=b&cur;b|=a&cur;a|=cur;
        }
        return u&(D==3?c:d);
    }
    M core(M u){
        for(;;){M v=degree(u);if(v==u)return v;u=v;}
    }
    M must(M u,M v){
        M kill=0;
        for(auto &arr:t){
            M left=v;
            for(M f:arr){
                left&=~core(u&~f);
                if(!left)break;
            }
            kill|=left;
        }
        return kill;
    }
    M reduce(M u,M req,bool pr){
        for(;;){
            u=core(u);if(req&~u)return 0;
            if(!pr)return u;
            M three=u^degree<4>(u);
            if(!three)return u;
            M kill=must(u,three);
            if(!kill)return u;
            if(kill&req)return 0;
            u&=~kill;
        }
    }
};
struct Solve:Cube{
  M fixed=0;
  bool pr=true,finish=false;
  unsigned long long maxnodes=1000000,vis=0,pass=0,hit=0;
  unordered_set<M> seen;
  void visit(M u){
    if(finish)return;
    vis++;
    u=reduce(u,fixed,pr);
    if(!u)return;
    if(!seen.insert(u).second)return;
    hit++;
    if(hit>maxnodes){finish=true;return;}
    int best=-100000,bestid=-1;
    M full=fixed;
    for(M h=fixed;h;h&=h-1){
        int w=countr_zero(h);
        M p=u&nb[w];
        if(popcount(p)==3)full|=p;
    }
    for(int i=0;i<15;i++){
        auto &arr=q[i];
        int score=0;bool okay=true;
        for(M cell:arr){
            M v=u&cell;
            if(!v){okay=false;break;}
            if(v&full)score+=20;
            else{
                score+=2*(4-popcount(v));
                M nn=0;
                for(M k=v;k;k&=k-1)nn|=nb[countr_zero(k)];
                score+=popcount(nn&u);
            }
        }
        if(okay&&score>best){best=score;bestid=i;}
    }
    if(bestid<0){
        cout<<u<<" "<<popcount(u)<<endl;pass++;
        if(pass>=50000)finish=true;
        return;
    }
    for(auto g:q[bestid])if(!(g&full))visit(u&~g);
  }
  void start(M u, M f,int limit,bool use){
    auto start=chrono::steady_clock::now();
    pr=use;fixed=f;maxnodes=limit;
    visit(u);
    cerr<<"visits "<<vis<<" unmasked "<<hit<<" possible "<<pass<<" incomplete "<<finish<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  }
};
int main(int argc,char **argv){
 int limit=atoi(argv[1]);
 M holes=bit(8)|bit(16)|bit(32);
 if(argc==3)holes|=strtoull(argv[2],nullptr,10);
 Solve a;a.start(~holes,1|bit(1)|bit(2)|bit(4),limit,true);
}
