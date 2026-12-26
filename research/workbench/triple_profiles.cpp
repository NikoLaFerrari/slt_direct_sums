#define main motif_main
#include "motif_enum.cpp"
#undef main
int main(){
 init();
 vector<M> l;
 for(M m=0;m<512;m++){
  bool ok=true;
  for(int j=0;j<2;j++) if(((m^strip(m,j))&~(dirs[j]<<(j==0?2:6)))!=0)ok=false;
  if(ok)l.push_back(m);
 }
 cerr<<"planes "<<l.size()<<endl;
 M counts[28]={},orbits=0;
 I perm={0,1,2};
 do{
  for(int signs=0;signs<8;signs++){
   array<int,27> trans={};
   for(int i=0;i<27;i++){
    int idx=0;
    for(int j=2;j>=0;j--){
     int a=value(i,perm[j]);
     if(a!=2)a^=(signs>>j)&1;
     idx=idx*3+a;
    }
    trans[i]=idx;
   }
   sym.push_back(trans);
  }
 }while(next_permutation(perm.begin(),perm.end()));
 vector<array<array<M,512>,3>>lookup(sym.size());
 for(int i=0;i<int(sym.size());i++)for(int j=0;j<3;j++)
  for(M m=0;m<512;m++){
   M x=0;
   for(M t=m;t;t&=t-1)x|=one(sym[i][9*j+countr_zero(t)]);
   lookup[i][j][m]=x;
  }
 for(M a:l)for(M b:l)for(M c:l){
  if((a^b)&~c)continue;
  M m=a|(b<<9)|(c<<18);
  M u=m^strip(m,0),v=m^strip(m,1),w=m^strip(m,2);
  if((u&v)|(v&w)|(u&w))continue;
  counts[popcount(m)]++;
  bool ok=true;
  for(auto &t:lookup)if((t[0][a]|t[1][b]|t[2][c])<m){ok=false;break;}
  if(!ok)continue;
  orbits++;
  cout<<m<<' '<<dim(m)<<' '<<popcount(u|v|w)<<' '<<peel(m)<<'\n';
 }
 cerr<<"orbits "<<orbits<<endl;for(int i=0;i<28;i++)if(counts[i])cerr<<i<<' '<<counts[i]<<endl;
}
