#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>
#include <set>
using namespace std;
constexpr int MAX=8,BS=70,M=4*BS;
using Perm=array<int,MAX>;
Perm inv(Perm p){
 Perm q=p;for(int j=0;j<MAX;j++)q[p[j]]=j;return q;
}
Perm id{0,1,2,3,4,5,6,7};
Perm relabel(Perm p,Perm h){
 auto g=inv(h);
 Perm q=id;for(int i=0;i<MAX;i++)q[i]=g[p[h[i]]];return q;
}
struct Step{
 Perm p;
 int root,rev;
 int y[M],src[35],tgt[35],foot[35];
 int Nf;
};
int n,m,pairs;
vector<int> subsets;
int idx[256],oi[BS][8],ix[M],bits[BS][4];
vector<Step> choices[5];int ports[5][2],f[M],adj[M];bool active[BS];

int root(int i){
 int x=i;while(f[x]!=x)x=f[x];
 while(i!=x){int v=f[i];f[i]=x;i=v;}return x;
}

// Store only the first n-1 images, since the last is determined.
int code(Perm p){
 int h=0;
 for(int i=0;i<n-1;i++)h=h*8+p[i];
 return h;
}
vector<int> pid[5];
int ident(int j,Perm p){
 int t=pid[j][code(p)];
 assert(t!=-1);return t;
}
void setup(int a,int b){
 for(int j=0;j<1<<n;j++)if(popcount(unsigned(j))==4){
  int w=0,k=subsets.size();idx[j]=k;subsets.push_back(j);
  for(int x=0;x<n;x++)if(j>>x&1){
   bits[k][w]=x;oi[k][x]=4*k+w;ix[4*k+w]=x;w++;
  }
 }

 m=a+b;
 for(int i=0;i<a;i++)ports[i][0]=ports[i][1]=i;
 for(int i=0;i<b;i++){ports[a+i][0]=a+2*i;ports[a+i][1]=a+2*i+1;}
 for(int j=0;j<m;j++)pid[j].resize(1<<(3*(n-1)),-1);
 Perm p=id;
 do{
  for(int j=0;j<m;j++){
   int u=ports[j][0],v=ports[j][1];
   if(p[u]!=v)continue;
   auto r=inv(p);
   if(u==v&&p>r)continue;
   Step d{};d.p=p;d.root=u;d.rev=v;
   pid[j][code(p)]=int(choices[j].size());
   if(u==v)pid[j][code(r)]=int(choices[j].size());
   for(int k=0;k<subsets.size();k++){
    int b=0;
    for(int q:bits[k])b|=1<<p[q];
    int i=idx[b];
    for(int a=0;a<4;a++){
     int l=4*k+a,g=oi[i][p[ix[l]]];
     d.y[l]=(subsets[k]>>u&1)&&ix[l]!=u?l:g;
    }
    if(subsets[k]>>u&1){
     d.src[d.Nf]=k;d.tgt[d.Nf]=i;d.foot[d.Nf]=oi[k][u];d.Nf++;
    }
   }
   choices[j].push_back(d);
  }
 }while(next_permutation(p.begin(),p.begin()+n));
}
using Config=array<const Step*,5>;
int score(const Config&c,int depth){
 const int t=subsets.size();
 iota(f,f+4*t,0);
 fill(active,active+t,true);
 for(int j=0;j<depth;j++){
  const auto& d=*c[j];
  for(int i=0;i<4*t;i++){
   int x=d.y[i];
   if(x!=i){
    int u=root(i),v=root(x);if(u!=v)f[u]=v;
   }
  }
 }
 for(int j=0;j<4*t;j++)f[j]=root(j);
 int rem=t;
 while(rem){
  fill(adj,adj+4*t,0);
  for(int i=0;i<depth;i++){
   const Step&d=*c[i];
   for(int j=0;j<d.Nf;j++)if(active[d.src[j]]&&active[d.tgt[j]])adj[f[d.foot[j]]]=1;
  }
  int last=rem;
  for(int k=0;k<t;k++)if(active[k]){
   if(!adj[f[4*k]]||!adj[f[4*k+1]]||!adj[f[4*k+2]]||!adj[f[4*k+3]]){active[k]=false;rem--;}
  }
  if(rem==last)break;
 }
 return rem;
}
using Signature=array<int,5>;
using U64=uint64_t;
struct Rename{
 Perm g,h;   // old to new, new to old
 int to[5];bool rev[5];
 Signature transform(Signature s,vector<int> const &orig) const{
  Signature z{};
  for(int j:orig){
   auto p=choices[j][s[j]].p;
   Perm q;
   for(int i=0;i<MAX;i++)q[i]=g[p[h[i]]];
   if(rev[j])q=inv(q);
   z[to[j]]=ident(to[j],q);
  }
  return z;
 }
};
vector<Rename> sym(vector<int> const &orig,vector<int> const &dest){
 vector<Rename> reps;Perm g=id;
 do{
  bool ok=true;
  Rename a{};a.g=g;a.h=inv(g);
  for(int j:orig){
   int u=g[ports[j][0]],v=g[ports[j][1]];
   int k=-1;
   for(int i:dest)if(ports[i][0]==min(u,v)&&ports[i][1]==max(u,v)){k=i;break;}
   if(k<0){ok=false;break;}
   a.to[j]=k;a.rev[j]=(u>v);
  }
  if(ok)reps.push_back(a);
 }while(next_permutation(g.begin(),g.begin()+n));
 assert(!reps.empty());
 return reps;
}
using Sigs=vector<Signature>;
struct Table{
 int count;
 vector<U64> data;
 void init(int i,int j){
  count=(int(choices[j].size())+63)/64;data.assign(count*choices[i].size(),0);
 }
 U64 *mask(int u){return data.data()+u*count;}
 void set(int u,int v){mask(u)[v/64]|=U64(1)<<(v&63);}
 bool get(int u,int v){return (mask(u)[v/64]>>(v&63))&1;}
};
Table tab[5][5];
Sigs reps2;
void paircheck(int i,int j){
 Table &ok=tab[i][j];ok.init(i,j);
 int key=(ports[i][0]!=ports[i][1])*2+(ports[j][0]!=ports[j][1]);
 static int id1[4]={-1,-1,-1,-1},id2[4];
 static Sigs good[4];
 long long tested=0;
 if(id1[key]<0){
  id1[key]=i;id2[key]=j;
  vector<int> src{i,j};
  auto grp=sym(src,src);
  Table seen;seen.init(i,j);
  for(int u=0;u<int(choices[i].size());u++)
   for(int v=0;v<int(choices[j].size());v++)if(!seen.get(u,v)){
    Signature s{};s[i]=u;s[j]=v;
    ++tested;
    Config c{&choices[i][u],&choices[j][v]};
    bool keep=score(c,2)==0;
    if(keep)good[key].push_back(s);
    for(auto &a:grp){
     auto z=a.transform(s,src);
     seen.set(z[i],z[j]);if(keep)ok.set(z[i],z[j]);
    }
   }
  cerr<<"Pair "<<key<<": "<<tested<<" tested, "<<good[key].size()<<" pass.\n";
 }else{
  vector<int> src{id1[key],id2[key]};
  auto grp=sym(src,{i,j});
  for(auto s:good[key])for(auto &a:grp){
   auto z=a.transform(s,src);ok.set(z[i],z[j]);
  }
 }
 if(i==0 && j==1)reps2=good[key];
}
vector<Rename> extensions(int k){
 // Before including generator k, the unused slots are interchangeable.
 // Try all choices of the new root or unordered pair among those slots.
 vector<Rename> reps;
 int t=ports[k][0];bool paired=(t!=ports[k][1]);
 for(int u=t;u<n;u++)for(int v=paired?u+1:u;v<(paired?n:u+1);v++){
  Rename a{};Perm h=id;
  h[t]=u;
  int i=t+1;if(paired)h[i++]=v;
  for(int x=t;x<n;x++)if(x!=u&&x!=v)h[i++]=x;
  assert(i==n);
  a.h=h;a.g=inv(h);
  for(int j=0;j<k;j++)a.to[j]=j;
  reps.push_back(a);
 }
 return reps;
}
Sigs extend(const Sigs &last,int k){
 vector<int> before(k);iota(before.begin(),before.end(),0);
 vector<int> after=before;after.push_back(k);
 auto grp=sym(after,after);
 auto ext=extensions(k);
 set<Signature> keep;
 long long tested=0,passed=0;
 int length=tab[0][k].count;
 for(auto &s:last){
  for(const auto &a:ext){
   auto z=a.transform(s,before);
   Config c{};
   U64 *ptr[5]{};
   for(int i=0;i<k;i++){ptr[i]=tab[i][k].mask(z[i]);c[i]=&choices[i][z[i]];}
   for(int l=0;l<length;l++){
    U64 w=ptr[0][l]&ptr[1][l];
    for(int i=2;i<k;i++)w&=ptr[i][l];
    while(w!=0){
     int v=64*l+countr_zero(w);w&=w-1;
     z[k]=v;c[k]=&choices[k][v];++tested;
     if(score(c,k+1))continue;
     ++passed;
     auto best=z;
     for(const auto &b:grp)best=min(best,b.transform(z,after));
     keep.insert(best);
    }
   }
  }
 }
 cerr<<k+1<<" steps: "<<tested<<" tested, "<<passed<<" pass, "<<keep.size()<<" marked types.\n";
 return {keep.begin(),keep.end()};
}
void report(Sigs const &Q){
 for(auto &s:Q){
  for(int j=0;j<m;j++){
   auto &t=choices[j][s[j]];
   cout<<t.root;
   for(int i=0;i<n;i++)cout<<t.p[i];cout<<" ";
  }
  cout<<"\n";
 }
}
int main(int argc,char **argv){
 if(argc!=4)return 1;
 n=atoi(argv[1]);int a=atoi(argv[2]),b=atoi(argv[3]);
 if(n<5||n>8||a<0||b<0||a+b<2||a+2*b>5)return 1;
 setup(a,b);
 cerr<<"n="<<n<<", "<<a<<" loops, "<<b<<" pairs\n";
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)paircheck(i,j);
 Sigs q=reps2;
 for(int k=2;k<m;k++)q=extend(q,k);
 report(q);
}
