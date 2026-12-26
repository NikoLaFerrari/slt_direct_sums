from pathlib import Path
src=Path("glue.cpp").read_text()
init=r"""
using Mask = unsigned;
struct State {Config v; array<Mask,cub> edits;};
struct Completer {
 int n,m;
 vector<vector<Mask>> by;
 Completer(int m,int n):n(n),m(m){
    assert(n*m<=20);
    by.resize(1<<(n*m));
    for(unsigned s=1;s<by.size();s++){
       char r[8]={},c[8]={};
       for(int i=0;i<m;i++)for(int j=0;j<n;j++)
          if(s>>(i*n+j)&1){r[i]++;c[j]++;}
       Mask forced=0,candidate=0;
       for(int i=0;i<m;i++)if(r[i]==1)forced|=1u<<i;else if(r[i])candidate|=1u<<i;
       for(int j=0;j<n;j++)if(c[j]==1)forced|=1u<<(m+j);else if(c[j])candidate|=1u<<(m+j);
       unsigned rmask=(1<<m)-1,cmask=((1<<(m+n))-1)^rmask;
       vector<Mask> sol;
       unsigned zero=1u<<(m+n);
       for(int k=0;k<=3;k++){
        if(k>0&&sol.size()&&sol[0]==forced)break;
        for(unsigned w=0;w<zero*2;w++){
          if((w&~(candidate|zero))||popcount(w)!=k)continue;
          auto z=forced|w;
          if(popcount(z&(rmask|zero))==1||popcount(z&(cmask|zero))==1)continue;
          bool sup=false;for(auto old:sol)if((old&z)==old)sup=true;
          if(!sup)sol.push_back(z);
        }
       }
       if(sol.empty()){cerr<<"bad s="<<s<<endl;abort();}
       by[s]=sol;
    }
 }
 void fill(const State& st,u* layer){
   array<Mask,64> sites{};
   u live=0;
   for(int i=0;i<m;i++)for(int j=0;j<n;j++){
     int k=(i+1)*b+j+1;
     u v=layer[k]=st.v[k];live|=v;
     while(v){sites[countr_zero(v)]|=1u<<(i*n+j);v&=v-1;}
   }
   while(live){
     int x=countr_zero(live);
     const auto &sol=by[sites[x]];
     unsigned z=sol[st.edits[x]%sol.size()];
     while(z){
       int i=countr_zero(z);z&=z-1;
       int k=i<m?(i+1)*b:i<m+n?i-m+1:0;
       layer[k]|=bit(x);
     }
     live&=live-1;
   }
 }
};
Completer* work;
"""
src=src.replace('Fitness score(const Config &v){',init+'\nFitness score(const State &st,u* dst=nullptr){\n  const auto &v=st.v;')
src=src.replace('layer[i*b]^=x;layer[j]^=x;layer[0]^=x;', '').replace('  int single=0;', '  work->fill(st,layer); if(dst)copy(layer,layer+a*b,dst);\n  int single=0;').replace("+(h.ne==0?.45:0)","")
src=src.replace("const Config &c,Fitness f,int k){", "const State &st,Fitness f,int k){u c[E]={};score(st,c);")
src=src.replace(' Config bc{};', ' work=new Completer(a-1,b-1); State bc{};').replace('  Config v{};', '  State v{};\n  for(auto &e:v.edits)e=rng();')
src=src.replace('))v[i*b+j]=pick();','))v.v[i*b+j]=pick();')
src=src.replace('auto w=v;mutate(w,keep);',r"""auto w=v;
   if(randn(10)<7)mutate(w.v,keep);
   else{
     u x=0;for(auto r:w.v)x|=r;
     int l=randn(4)?1:randn(10)+1;
     for(int p=0;p<l;p++)w.edits[countr_zero(rmone(x))]=rng();
   }""")
src=src.replace('(.04:', '(.04:').replace('?.04:.22','?.065:.18')
Path("glue2.cpp").write_text(src)
