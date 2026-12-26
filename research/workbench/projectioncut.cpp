#define main unused_main
#include "poolcheck.cpp"
#undef main
#include <queue>
constexpr int M=1024;
int nx[5][4][1024],raw[5][1024],release0[10][1024];
int p3[10][1024];
int degree0[1024],count0[1024],pairmates[1024];
int expb[1024][5],nexp[1024],seen0[1024],step0=0;
bool active0[1024];
int line0[3][16],m3[64],ct0=0;
int vis[1024];
int sc[10];
bool rankthree(const int *x,int n){
 if(n<8)return false;
 for(int d=0;d<10;d++){
  int m=0,q[64];++ct0;
  for(int j=0;j<n;j++){
   int u=p3[d][x[j]];
   if(m3[u]!=ct0){m3[u]=ct0;q[m++]=u;}
  }
  while(m>=8){
   int last=m;
   for(int i=0;i<3;i++){
    fill(line0[i],line0[i]+16,0);
    for(int k=0;k<m;k++)line0[i][raw[i][q[k]]]++;
    int sz=0;
    for(int k=0;k<m;k++)if(line0[i][raw[i][q[k]]]!=1)q[sz++]=q[k];
    m=sz;
   }
   if(m==last)return true;
  }
 }
 return false;
}
int main(int argc,char**argv){
 for(int i=0;i<M;i++){
  int n=0;
  for(int j=0;j<5;j++){
   raw[j][i]=fold(i,j);
   for(int a=0;a<4;a++)nx[j][a][i]=(i&~(3<<(2*j)))|(a<<(2*j));
   for(int k=0;k<j;k++)p3[n++][i]=fold(raw[j][i],k);
  }
 }
 string s;int cnt=0,pass=0,fully=0,threenon=0,initialfull=0;
 map<int,int> sizes,fsize;
 while(getline(cin,s)){
  Table a(s);cnt++;
  int L[1024],N=0;
  fill(active0,active0+1024,false);
  for(int k=0;k<9;k++)for(int j=0;j<64;j++)if(a.t[k][j]){
   int v=(k/3*4+k%3)*64+j;
   L[N++]=v;active0[v]=true;
  }
  int n=N,ini=-1,numcut=0;
  while(n){
   int m=0;
   for(int i=0;i<n;i++){
    int v=L[i];
    int act=0,r=0;
    for(int j=0;j<5;j++){
     int c=0,u=0;
     for(int k=0;k<4;k++){
      int w=nx[j][k][v];
      if(w!=v&&active0[w]){c++;u=w;}
     }
     if(c)act++;
     if(c==1)expb[v][r++]=u;
    }
    if(act<4){active0[v]=false;continue;}
    L[m++]=v;
    nexp[v]=act==4?r:0;
   }
   if(m!=n){n=m;continue;}
   if(ini<0){ini=m;pass++;sizes[ini]++;if(ini==N)initialfull++;}
   int hit=-1;
   for(int i=0;i<n;i++)if(nexp[L[i]]){
     int r=1;
     vis[0]=L[i];seen0[L[i]]=++step0;
     for(int k=0;k<r;k++){
      int v=vis[k];
      for(int j=0;j<nexp[v];j++){
       int u=expb[v][j];
       if(seen0[u]!=step0){vis[r++]=u;seen0[u]=step0;}
      }
     }
     if(rankthree(vis,r)){hit=i;break;}
   }
   if(hit<0)break;
   active0[L[hit]]=false;L[hit]=L[--n];numcut++;
  }
  if(n){
   fully++;fsize[n]++;cout<<cnt<<" "<<N<<" "<<ini<<" "<<n<<" "<<numcut<<"\n";
  }
 }
 cerr<<cnt<<" initialfull "<<initialfull<<" min4 "<<pass<<" pass "<<fully<<endl;
 if(fsize.size())cerr<<fsize.begin()->first<<" .. "<<fsize.rbegin()->first<<endl;
}
