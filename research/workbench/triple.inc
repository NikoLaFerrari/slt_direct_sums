// Optional three-loop filter. Expand the surviving types on slots 0,1,2
// to their labeled copies. Store possible third loops at each pair.
constexpr int MAXWORDS=42;
using Word=array<U64,MAXWORDS>;
vector<Word> triples;
vector<int> pairid;
int nloop;
void maketriples(Sigs const &Q){
 nloop=choices[0].size();
 assert(nloop<=MAXWORDS*64);
 vector<int> src{0,1,2};
 auto grp=sym(src,src);
 pairid.assign(nloop*nloop,-1);
 int s=0;
 for(int u=0;u<nloop;u++)for(int v=0;v<nloop;v++)
   if(tab[0][1].get(u,v))s++;
 triples.reserve(s);
 for(auto &x:Q)for(auto &h:grp){
  auto z=h.transform(x,src);
  auto &name=pairid[z[0]*nloop+z[1]];
  if(name<0){
   name=triples.size();
   triples.emplace_back(Word{});
  }
  triples[name][z[2]/64]|=U64(1)<<(z[2]%64);
 }
 cerr<<"Three-loop table has "<<triples.size()<<" entries.\n";
}
struct Tripmap{
 int i,j;
 vector<int> cvt[3];
 const Word *ptr;
 Tripmap(int i,int j,int k):i(i),j(j),ptr(nullptr){
   Perm h=id;
   h[0]=i;h[1]=j;h[2]=k;
   int t=3;
   for(int a=0;a<MAX;a++)if(a!=i&&a!=j&&a!=k)h[t++]=a;
   auto g=inv(h);
   for(int u=0;u<3;u++){
    for(auto &c:choices[h[u]]){
     Perm p;
     for(int v=0;v<MAX;v++)p[v]=g[c.p[h[v]]];
     cvt[u].push_back(ident(u,p));
    }
   }
 }
 bool set(Signature const &z){
  int b=pairid[cvt[0][z[i]]*nloop+cvt[1][z[j]]];
  if(b<0)return false;
  ptr=&triples[b];return true;
 }
 bool contains(int x) const{
  int u=cvt[2][x];return ((*ptr)[u/64]>>(u%64))&1;
 }
};
