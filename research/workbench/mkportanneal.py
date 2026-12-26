from pathlib import Path
src=Path('repair5.cpp').read_text()
s=src[:src.index('bool fix(')]
s=s.replace('if(h.nBad<=25&&h.ok>=3)','if(h.nBad<=38&&h.ok>=3)').replace('max(0,85-n)*.091','max(0,70-n)*.091')
s=s.replace('h.val-=(h.nBad-k)*.113;', 'h.val-=(h.nBad-k)*.114;')
s+=r"""
using Box=array<unsigned,27>;
vector<int> validg;
array<State,27*16> cube;
int at(int i,int j,int k,int l,int t){return i*256+j*64+k*16+l*4+t;}
bool valid(int p){
 for(int i=0;i<4;i++){
  int base=15<<(i*4);
  if(popcount(unsigned(p&base))==1||popcount(unsigned((p>>i)&0x1111))==1)return false;
 }
 return true;
}
void setup(){
 for(int i=1;i<=65535;i++)if(valid(i)){
  bool ok=true;
  for(int j=0;j<16;j++)if((i>>j&1)&&(j/4>=wid[2]||j%4>=wid[3]))ok=false;
  if(ok)validg.push_back(i);
 }
 for(int z=0;z<27;z++)for(int j=0;j<16;j++){
  int a=1+z/9,b=1+z/3%3,c=1+z%3;
  for(int x:{0,a})for(int y:{0,b})for(int t:{0,c})put(cube[z*16+j],at(x,y,j/4,j%4,t));
 }
}
State unbox(const Box &v){
 State q{};
 for(int z=0;z<27;z++)for(unsigned c=v[z];c;c&=c-1){
   auto &t=cube[z*16+countr_zero(c)];
   for(int j=0;j<16;j++)q[j]^=t[j];
 }
 return q;
}
int already(const Box&c){
 int k=randn(27);if(c[k])return k;
 for(int i=k+1;i<k+27;i++)if(c[i%27])return i%27;
 return k;
}
unsigned nonzero(){
 if(randn(10)<4){
   int a=randn(wid[2]),b=randn(wid[2]-1),c=randn(wid[3]),d=randn(wid[3]-1);b+=b>=a;d+=d>=c;
   return (1<<(4*a+c)) | (1<<(4*a+d))|(1<<(4*b+c))|(1<<(4*b+d));
 }
 return validg[randn(validg.size())];
}
void step(Box&v){
 int a=already(v),b=randn(27),r=randn(100);
 if(r<17){swap(v[a],v[b]);return;}
 if(r<30){v[b]=nonzero();return;}
 if(r<37){v[b]=v[a];return;}
 if(r<50){v[a]=0;return;}
 if(r<57){v[a]=nonzero();return;}
 int axis=randn(3),d=axis==0?1:axis==1?3:9;
 int t=a-(a/d%3)*d;
 int s=t+randn(3)*d;
 bool require=randn(2);
 for(int z=0;z<20;z++){
  int j=randn(wid[2])*4+randn(wid[3]);
  unsigned p=1<<j;if(r>90&&randn(2))p=nonzero();
  if(require&&!valid(v[a]^p))continue;
  if(r>=75&&s!=a){if(require&&!valid(v[s]^p))continue;v[s]^=p;}
  v[a]^=p;return;
 }
}
void dump(const State&w,const Fitness &g,int rep,int k){
 cout<<"[4,4,[";for(int z=0;z<16;z++){if(z)cout<<",";cout<<w[z];}cout<<"]]"<<endl;
 cerr<<rep<<"."<<k<<" val "<<g.val<<" N "<<g.N<<" bad "<<g.nBad<<" actual "<<bad(w)<<" ok "<<g.ok;
 for(int i=0;i<5;i++)cerr<<" "<<g.post[i]<<"/"<<g.pre[i];cerr<<"\n";
}
int main(int argc,char **argv){
 mode=atoi(argv[1]);for(int i=0;i<5;i++)wid[i]=argv[2][i]-48;int seed=atoi(argv[3]);
 rng.seed(seed);int reps=atoi(argv[4]),rounds=atoi(argv[5]);init();prep();setup();
 Box start{};int id,k;
 if(argc>6)while(cin>>id>>k)start[9*(id/100-1)+3*(id/10%10-1)+id%10-1]=k;
 Box best=start; Fitness bf{};bf.val=1e5;int total=0;
 for(int r=0;r<reps;r++){
  Box v;
  if(r%5==0&&start!=Box{})v=start;
  else if(r%5<3&&r)v=best;
  else{
   v={};int choices=7+randn(12);
   for(int i=0;i<choices;i++)v[randn(27)]=nonzero();
  }
  Fitness f=score(unbox(v));
  for(int n=0;n<rounds;n++){
    Box w=v;step(w);
    if(randn(10)==0)step(w);if(w==v||w==Box{})continue;
    auto u=unbox(w);Fitness g=score(u);
    if(g.val<bf.val||(g.ok==5&&g.nBad==0&&g.N)){
      bf=g;best=w;dump(u,g,r,n);if(g.ok==5&&g.nBad==0&&g.N)return 0;
    }else if(g.ok==5&&g.nBad<=2&&randn(500)==0&&total<500){dump(u,g,r,n);total++;}
    double temp=(r%5==1?.041:r%5==2?.098:.17)*exp(-4.3*n/rounds);
    if(g.val<=f.val||double(rng())/4294967296.<exp((f.val-g.val)/temp)){v=w;f=g;}
  }
 }
}
"""
Path('portanneal.cpp').write_text(s)

