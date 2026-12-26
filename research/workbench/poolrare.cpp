#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <string>
using namespace std;
struct Table{
 bool t[9][64]={};
 Table(string line){
  vector<int> data;int num=0;
  for(char c:line)if('0'<=c&&c<='9')num=num*10+c-'0';else if(num){data.push_back(num);num=0;}
  assert(data[0]==3&&data[1]==3&&data.size()%2==0);
  for(unsigned i=2;i<data.size();i+=2){
    int w=data[i],mask=data[i+1];
    for(int k=0;k<9;k++)if((mask>>k)&1)
     for(int x:{0,w/100})for(int y:{0,w/10%10})for(int z:{0,w%10})t[k][16*x+4*y+z]^=true;
  }
 }
};
int fold(int w,int omit){
 int s=1<<(omit*2);return w%s+(w/(4*s))*s;
}
int main(){
 string s;int cnt=0,oA=0,oB=0;
 map<int,int> sizes,iso,pairs,sing,holes,cost;
 map<pair<int,int>,int> arg;
 while(getline(cin,s)){
  Table a(s);cnt++;int n=0,isolated=0,doub=0,mult=0,amb=0,d1=0,bad=0;
  bool role[3][4][3]={};
  for(int j=0;j<64;j++){
   int x=j/16,y=j/4%4,z=j%4;int v[3]={x,y,z};int zeros=(!x)+(!y)+(!z);
   int freq[2][3]={};bool needs[2]={};
   for(int k=0;k<9;k++)if(a.t[k][j]){n++;freq[0][k/3]++;freq[1][k%3]++;}
   for(int k=0;k<9;k++)if(a.t[k][j]){
    int aa=(freq[0][k/3]<2),bb=(freq[1][k%3]<2);
    needs[0]|=aa;needs[1]|=bb;
    assert(zeros||(!aa&&!bb));
    if(aa&&bb)isolated++;
    if(aa||bb)bad++;
    for(int i=0;i<3;i++){
     int r=0;
     for(int t=0;t<4;t++)r+=a.t[k][(j&~(3<<(2*i)))|(t<<(2*i))];
     assert(r>=2&&r%2==0);
    }
   }
   if((needs[0]||needs[1])&&zeros==1){
    if(needs[0]&&needs[1])doub++;
    int k=x?(y?2:1):0;for(int i=0;i<3;i++)if(i!=k)role[i][v[i]][k]=true;
   }
   if((needs[0]||needs[1])&&zeros>=2)d1++;
  }
  for(int i=0;i<3;i++)for(int x=1;x<4;x++)if(count(role[i][x],role[i][x]+3,true)==2)mult++;
  for(int d=0;d<5;d++){
   bool R[256]={};
   for(int k=0;k<9;k++)for(int j=0;j<64;j++)if(a.t[k][j])R[fold(((k/3*4+k%3)*64+j),d)]=true;
   while(true){
    int count[4][64]={};int total=0,removed=0;
    for(int w=0;w<256;w++)if(R[w]){
     total++;for(int q=0;q<4;q++)count[q][fold(w,q)]++;
    }
    if(!total)break;
    for(int w=0;w<256;w++)if(R[w]){
     for(int q=0;q<4;q++)if(count[q][fold(w,q)]==1){R[w]=false;removed++;break;}
    }
    assert(removed);
   }
  }
  sizes[n]++;iso[isolated]++;pairs[doub]++;sing[d1]++;holes[mult]++;cost[bad]++;
  if(isolated<=2||mult<=6||doub<=3||d1<7||bad<=40)cout<<cnt<<" "<<n<<" "<<isolated<<" "<<doub<<" "<<d1<<" "<<mult<<" "<<bad<<"\n";
 }
 auto report=[](auto&c,string s){cerr<<s<<" "<<c.begin()->first<<" at "<<c.begin()->second<<" through "<<c.rbegin()->first<<"\n";};
 report(sizes,"size");report(iso,"doubly deficient");report(pairs,"deficits on same pair");report(sing,"deficit singletons and empty");report(holes,"multirole");report(cost,"bad rows");cerr<<"checked "<<cnt<<endl;
}
