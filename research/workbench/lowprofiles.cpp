#define NOCOMPUTE
#include "tag3bits.cpp"
int main(){
 Shape q(5);
 vector<pair<M,M>> halves[17];
 for(M m=0;m<65536;m++){
  if(q.degree(m,1)!=m)continue;
  M miss=m^q.degree(m,2);halves[popcount(m)].push_back({m,miss});
 }
 long long count[11][11]={};
 ofstream out("low5.bin",ios::binary);
 for(int a=0;a<=16;a++)for(int b=a;b<=16&&a+b<=26;b++){
     if(a+b<4)continue;
     for(auto [m,c]:halves[a])for(auto [l,d]:halves[b]){
       if((c&~l)||(d&~m))continue;
       M u=m|(l<<16);
       M js=q.shatters(u,2);
       if(q.shatters(u,4))continue;
       M ts=q.shatters(u,3);
       int j=popcount(js),t=popcount(ts);
       count[j][t]+=(a==b?1:2);
       if(j<=7){out.write((char*)&u,4);if(a!=b){M f=q.neighbor(u,4);out.write((char*)&f,4);}}
     }
 }
 for(int j=1;j<=10;j++){cout<<j;for(int t=0;t<=10;t++)cout<<' '<<count[j][t];cout<<endl;}
}
