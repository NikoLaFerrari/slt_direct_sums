#define main motif_main
#include "motif_enum.cpp"
#undef main
#include <fstream>
#include <tuple>
#include <chrono>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using U = unsigned long long;
struct Level {
 M a=0,bd=0;
 int n=0,e=0;
 M plane[3]={};
 M alt[3]={};
 Level(M x) : a(x) {
    for(int j=0;j<3;j++){
       bd|=a^strip(a,j);
       for(M t=a;t;t&=t-1){
         int i=countr_zero(t);
         plane[j]|=one(value(i,(j+1)%3)+3*value(i,(j+2)%3));
       }
       alt[j]=plane[j]&~((plane[j]>>3)&(plane[j]>>6));
    }
    n=popcount(a);e=dim(a);
 }
};
M banbit[512];bool leafless[512];
vector<Level> sets(bool norm){
 vector<M> l;vector<Level> ret;
 for(M m=0;m<512;m++){
  bool ok=true;
  for(int j=0;j<2;j++) if(((m^strip(m,j))&~(dirs[j]<<(j==0?2:6)))!=0)ok=false;
  if(ok)l.push_back(m);
 }
 ifstream fin("triple_profiles.txt");
 int tmp; M x; unordered_set<M>allowed;
 while(fin>>x>>tmp>>tmp>>tmp)allowed.insert(x);
 for(M a:l)for(M b:l)for(M c:l){
  if((a^b)&~c)continue;
  M m=a|(b<<9)|(c<<18);
  if(!m||(norm&&!allowed.count(m)))continue;
  M u=m^strip(m,0),v=m^strip(m,1),w=m^strip(m,2);
  if((u&v)|(v&w)|(u&w))continue;
  Level h(m);
  if(!leafless[h.plane[0]]||!leafless[h.plane[1]]||!leafless[h.plane[2]])continue;
  ret.push_back(h);
 }
 sort(ret.begin(),ret.end(),[](auto &a,auto &b){return a.n>b.n;});
 return ret;
}
bool ok0(const Level &a,const Level &b){
    for(int j=0;j<3;j++){
        M x=a.plane[j],y=b.plane[j];
        if((banbit[x]&~y)||(banbit[y]&~x))return false;
    }
    M u=a.a|b.a;
    M s[3];
    for(int j=0;j<3;j++){
        const int d=j==0?1:j==1?3:9;
        M x=u&(u>>d)&(u>>(2*d))&dirs[j];
        s[j]=x|(x<<d)|(x<<(2*d));
    }
    return !((a.bd&b.bd)&~(s[0]|s[1]|s[2])); // strengthen separately
}
M nb[27][3];bool priv[27][3];
struct Frame{
 M bits[2],d[2];
 int count=0;
 U state=0,defect=0;
 U mandatory[54]={};
 Frame(const Level &a,const Level &b){
    bits[0]=a.a;bits[1]=b.a;
    d[0]=a.bd|(a.a&~b.a);
    d[1]=b.bd|(b.a&~a.a);
    state=(U(bits[1])<<27)|bits[0];defect=(U(d[1])<<27)|d[0];
    for(int z=0;z<2;z++){
        for(M t=bits[z];t;t&=t-1){
            int w=countr_zero(t); U &r=mandatory[w+27*z];auto req=one(w)&d[z];
            for(int j=0;j<3;j++)if(req||priv[w][j]){
               M q=bits[z]&nb[w][j];
               if(popcount(q)==1)r|=U(q)<<(27*z);
            }
            if(req&&(one(w)&bits[1-z]))r|=U(one(w))<<(27*(1-z));
        }
    }
 }
 U reach(U src)const{
    U delta=src;
    while(delta){
        int w=countr_zero(delta);delta&=delta-1;
        delta|=mandatory[w]&~src;src|=mandatory[w];
    }
    return src;
 }
};
U edge[4][4][9]; bool cyc[512];
bool fastcheck(const Frame &f,int &marked,int &copied){
    U hit=f.reach(f.defect);
    marked=popcount(hit);
    if(marked>32)return false;
    copied=0;
    for(U t=f.defect;t;t&=t-1){
        U h=f.reach(t&-t);
        for(int i=0;i<4;i++)for(int j=0;j<i;j++){
           M p=0;
           for(int k=0;k<9;k++)if(edge[i][j][k]&h)p|=one(k);
           if(cyc[p])return false;
        }
    }
    for(int i=0;i<4;i++){
        for(int j=0;j<i;j++)for(int k=0;k<9;k++){
           if(!edge[i][j][k])continue;
        }
    }
    return true;
}
void setup(){
 init();
 for(int i=0;i<27;i++)for(int j=0;j<3;j++){
    int d=j==0?1:j==1?3:9;
    priv[i][j]=value(i,j)<2;
    for(int a=0;a<3;a++)if(a!=value(i,j))nb[i][j]|=one(i+(a-value(i,j))*d);
 }
 for(M m=0;m<512;m++){
    leafless[m]=strip(m,0)==m&&strip(m,1)==m;
    for(int t=0;t<9;t++)if(m&one(t))for(int j=0;j<2;j++)if(popcount(m&nb[t][j])<2)banbit[m]|=one(t);
    cyc[m]=peel(m,2)!=0;
 }
 for(int z=0;z<2;z++)for(int t=0;t<27;t++)
   for(int i=0;i<4;i++)for(int j=0;j<i;j++)
    edge[i][j][(i==3?z:value(t,i))+3*value(t,j)]|=1ull<<(t+27*z);
}
int main(int argc,char **argv){
 setup();
 auto aa=sets(true),bb=sets(false);cerr<<aa.size()<<" "<<bb.size()<<endl;
 int lim=argc>1?atoi(argv[1]):44;int mode=argc>2?atoi(argv[2]):1;
 long long counters[20]={};
 map<array<int,4>,int> counts;map<int,int>zc;
 auto start=chrono::steady_clock::now();
 ofstream out("mixpairs-"+to_string(lim)+"-"+to_string(mode)+".txt");
 for(auto &a:aa){
   if(a.n*2<lim)break;
   for(auto &b:bb){
     if(a.n+b.n<lim)break;
     if(a.n<b.n)continue;
     counters[0]++;
     if((a.bd&~b.a)||(b.bd&~a.a))continue;
     if(popcount(a.bd|b.bd)>4)continue;
     counters[1]++;
     M c=a.a&b.a;
     if(popcount(c)>19||peel(c))continue;
     counters[2]++;
     if(!ok0(a,b))continue;
     counters[3]++;
     int nx=0,ny=0;
     if(mode){
        Frame frame(a,b);
        if(!fastcheck(frame,nx,ny))continue;
     }
     counters[4]++;
     counts[{a.n+b.n,popcount(c),popcount(a.bd)+popcount(b.bd),popcount(a.bd|b.bd)}]++;
     zc[nx]++;
     if(mode>=2)out<<a.a<<' '<<b.a<<' '<<nx<<' '<<ny<<'\n';
   }
 }
 for(int j=0;j<8;j++)cerr<<counters[j]<<' ';cerr<<"time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 for(auto &[x,n]:counts)cout<<x[0]<<' '<<x[1]<<' '<<x[2]<<' '<<x[3]<<' '<<n<<endl;
 for(auto &[i,n]:zc)cerr<<i<<'='<<n<<' ';cerr<<endl;
}
