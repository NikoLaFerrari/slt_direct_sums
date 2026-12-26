#define main no_main
#include "fproof.cpp"
#undef main
#include <random>
#include <cmath>
#include <chrono>
#include <fstream>
#include <cassert>
mt19937 gen;
inline int rn(int b){return uint64_t(gen())*b>>32;}
struct Solver {
 Input &p;
 int ne[2],nv[2],mod;
 vector<vector<Edge>> g;
 vector<vector<Edge>> s;
 vector<array<int,4>> lines;
 vector<u32> pending;
 vector<Line> line;
 vector<int> seen;
 vector<char> marked;
 vector<int> all;
 int tick=0;
 Solver(Input &x,int m):p(x),mod(m){
  ne[0]=p.g.size()+p.parts.size()+1;ne[1]=p.k.size()+p.parts.size()+1;
  g={p.g,p.k};s.resize(2);
  for(int q=0;q<2;q++){
   nv[q]=0;for(auto [i,j]:g[q])nv[q]=max({nv[q],i+1,j+1});
  }
  seen.resize(m*ne[0]*ne[1]);
  line.resize((nv[0]*m+1)*ne[1]+(nv[1]*m+1)*ne[0]);
 }
 int move(int s,int x,int d){if(x==-1)return nv[s]*mod;
  x+=d*nv[s];if(x<0)x+=nv[s]*mod;if(x>=nv[s]*mod)x-=nv[s]*mod;return x;}
 void add(int e,int f,int d){
   if(d<0)d+=mod;
   int t=(e*ne[1]+f)*mod+d;
   if(seen[t]==tick)return;
   seen[t]=tick;
   const int offset=(nv[0]*mod+1)*ne[1];
   const int a=lines.size();
   lines.push_back({move(0,g[0][e][0],-d)*ne[1]+f,move(0,g[0][e][1],-d)*ne[1]+f,offset+move(1,g[1][f][0],d)*ne[0]+e,offset+move(1,g[1][f][1],d)*ne[0]+e});
   for(int l:lines.back())line[l].add(a);
 }
 int eval(){
  tick++;lines.clear();pending.clear();fill(line.begin(),line.end(),Line());
  for(int i=0;i<2;++i){
   const auto& base=i==0?p.g:p.k;
   g[i].resize(base.size());
   int prev=-1;
   s[i].clear();
   auto step=[&](int w){
    s[i].push_back({int(g[i].size()),0});
    g[i].push_back({prev,w});prev=w;
   };
   for(const auto& part:p.parts){
    const vector<int>& seg=part.path[i];
    auto [x,y]=g[i][seg[0]];
    if(seg.size()>1){
     auto [a,b]=g[i][seg[1]];
     if(a==x||b==x)swap(x,y);
    }
    const int d=part.shift*nv[i];step(x+d);prev-=d;
    for(int e:seg){
     prev=base[e][0]+base[e][1]-prev;
     s[i].push_back({e,part.shift});
    }
    prev+=d;
   }
   step(0);
  }
  for(auto [e,f,z]:p.seed)add(e,f,0);
  for(auto &t:p.strips){
   for(auto [e,a]:s[0])for(int f:t[1])add(e,f,-a);
   for(auto [f,b]:s[1])for(int e:t[0])add(e,f,b);
  }
  for(auto [e,a]:s[0])for(auto [f,b]:s[1])if(a&&b)add(e,f,b-a);
  marked.assign(lines.size(),0);
  for(auto l:line)if(l.size==1&&!marked[l.last]){pending.push_back(l.last);marked[l.last]=1;}
  for(size_t j=0;j<pending.size();j++){
   int u=pending[j];for(int h:lines[u]){
    auto &l=line[h];l.remove(u);
    if(l.size==1&&!marked[l.last]){pending.push_back(l.last);marked[l.last]=1;}
   }
  }
  return int(lines.size()-pending.size());
 }
 void show(){
  cout<<"found "<<mod<<" "<<eval();for(auto& u:p.parts)cout<<" "<<u.shift;cout<<endl;
 }
};
int main(int argc,char**argv){
 Input p;
 gen.seed(atoi(argv[1]));int N=atoi(argv[2]),reps=atoi(argv[3]);
 for(int m=atoi(argv[4]);m>int(p.parts.size());m--){
  Solver trial(p,m);int n=p.parts.size();
  int best=100000;
  vector<int> a(m-1);iota(a.begin(),a.end(),1);
  for(int j=0;best&&j<reps;j++){
   shuffle(a.begin(),a.end(),gen);
   for(int k=0;k<n;k++)p.parts[k].shift=a[k];
   int sc=trial.eval();best=min(best,sc);
   if(!sc)trial.show();
   for(int t=0;t<N&&best;t++){
    int i=rn(n),v=rn(m-1);if(i==v)continue;
    swap(a[i],a[v]);p.parts[i].shift=a[i];if(v<n)p.parts[v].shift=a[v];
    int b=trial.eval();
    if(b<best){best=b;if(!best)trial.show();}
    double T=180*pow(0.01,double(t)/N);
    if(b<=sc||(rn(10000000)+0.5)*1e-7<exp((sc-b)/T)){sc=b;}
    else{swap(a[i],a[v]);p.parts[i].shift=a[i];if(v<n)p.parts[v].shift=a[v];}
   }
  }
  cerr<<"m "<<m<<" best "<<best<<endl;
 }
}

