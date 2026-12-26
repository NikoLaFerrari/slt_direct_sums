#define main ignored
#include "quick.cpp"
#undef main
#include <tuple>
int W;
int main(int argc,char**argv){M m=stoul(argv[1]);W=atoi(argv[2]);int cap=argc>3?atoi(argv[3]):W/3;listsub(m,0);sort(item.begin(),item.end(),[](auto a,auto b){return tie(a.w,a.u)<tie(b.w,b.u);});prices.build(m,item);
 long long rows[50]{},nodes=0;int n=item.size();item.insert(item.begin(),{});
 for(int i=1;i<=n;i++){
    auto a=item[i];if(a.w>cap)break;
    if(!a.d)rows[a.w]++;
    for(int j=1;j<=i;j++){
      auto b=item[j];int w=a.w+b.w;if(w>cap)break;
      M d=(a.d&~b.u)|(b.d&~a.u),u=a.u|b.u;
      if(!d)rows[w]++;
      for(int k=1;k<=j;k++){
         auto c=item[k];if(w+c.w>cap)break;nodes++;
         if((d&~c.u)||(c.d&~u))continue;
         rows[w+c.w]++;
      }
    }
 }
 cerr<<m<<" W "<<W<<" nodes "<<nodes<<endl;
 for(int i=1;i<=cap;i++)cout<<i<<" "<<rows[i]<<endl;
}
