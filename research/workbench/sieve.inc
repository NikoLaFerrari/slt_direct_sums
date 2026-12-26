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
