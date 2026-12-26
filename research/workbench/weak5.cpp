#define main firstmain
#include "top5.cpp"
#undef main
M fJ(M m, M need,int r=2) {
 M out=0;int b=0;
 for(auto &q:A.masks[r]){
    M v=0;
    for(M h:q){v|=A.prune(m&~h);if(!(need&~v))break;}
    if(need&~v)out|=one(b);
    b++;
 }
 return out;
}
void solve(int cap){
 int cnt[11][11][11]={};
 int h=16;vector<pair<M,M>> halves[17];
 for(M m=0;m<65536;m++){
  if(A.degree(m,1)!=m)continue;
  M miss=m^A.degree(m,2);
  halves[popcount(m)].push_back({m,miss});
 }
 for(int a=0;a<=16;a++)for(int b=a;b<=16&&a+b<=cap;b++){
     if(a+b<4)continue;
     for(auto [m,c]:halves[a])for(auto [l,d]:halves[b]){
       if((c&~l)||(d&~m))continue;
       M u=m|(l<<16);
       M t=A.shatters(u,3);
       if(popcount(t)>cap-16||A.shatters(u,4))continue;
       M need=u^A.degree(u,3);
       if(t&&(A.forced(u,3)&need))continue;
       M js=A.shatters(u,2),force=fJ(u,need);
       cnt[popcount(t)][popcount(js)][popcount(force)]+=(a==b?1:2);
     }
 }
 for(int k=0;k<=cap-16;k++)for(int j=1;j<=10;j++){
    for(int f=0;f<=j;f++)if(cnt[k][j][f]){
        cout<<k<<" "<<j<<" "<<f;
        for(int z=0;z<=j;z++)cout<<' '<<cnt[k][j][z];cout<<endl;break;
    }
 }
}
int main(int argc,char **argv){solve(atoi(argv[1]));}
