from pathlib import Path
src=Path('costsym.cpp').read_text()
i=src.index('vector<Layer> item;')
top='''#include "ordpr.cpp"\n'''
src='''#include <cassert>
#define main none
#include "ord3.cpp"
#undef main
#include "dual.hpp"
'''+Path('ordpr.cpp').read_text().split('#include "dual.hpp"')[1].split('int main()')[0]+src[src.index('vector<int> exc;'):]
src=src.replace('auto [x,y,t,q,c]=item[k];','auto [x,y,t,q,p,c,tb,tm]=item[k];').replace('constexpr int N=32;', 'constexpr int N=42; int cap=41;')
src=src.replace('r>=3||c>=3','r>=cap||c>=cap').replace('for(int z=0;z<3;z++){rc','if(cap==3)for(int z=0;z<3;z++){rc').replace('if(n>=8){','if(cap==3&&n>=8){').replace('for(int z=0;z<5;z++)d+=(plane>>(w^(1<<z)))&1;', 'd=degree(w,plane);')
src=src.replace('max_element(p.begin(),p.end())>=3','max_element(p.begin(),p.end())>=cap').replace('max_element(q.begin(),q.end())>=3','max_element(q.begin(),q.end())>=cap')
src=src.replace('1023','4095')
i=src.index(' bool violates(');j=src.index(' struct Choice',i)
src=src[:i]+''' bool violates(Need *rs,int n,int pos,M add){
   int a=add&255,b=add>>8&255,c=add>>16;
   bool pure=sh[a|b|c][3];int x=sh[a][2],y=sh[b][2],z=sh[c][2];
   int u=x&y,v=x&z,w=y&z;
   if(!(pure||u||v||w))return false;
   for(int i=0;i<n;i++)if(i!=pos){
      M r=rs[i].u;
      if(pure&&sh[(r|r>>8|r>>16)&255][3])return true;
      int X=sh[r&255][2],Y=sh[r>>8&255][2],Z=sh[r>>16][2];
      if((u&X&Y)||(v&X&Z)||(w&Y&Z))return true;
      u|=X&Y;v|=X&Z;w|=Y&Z;
   }
   return false;
 }
''' +src[j:]
i=src.index(' vector<Layer> data;');j=src.index(' auto cmp=',i)
src=src[:i]+''' cap=argc>3?atoi(argv[3]):41;
 listsub(plane,0);vector<Layer> data;swap(data,item);prices.build(plane,data);
 if(4*prices.sum(plane)>w*scale){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}
 for(auto l:data)if(l.w<=w&&Demand{plane,plane,plane,plane}.add(l).bound()<=(w-l.w)*scale)item.push_back(l);
 sort(item.begin(),item.end(),[](auto a,auto b){return tie(a.w,a.u)<tie(b.w,b.u);});
 for(int k=0;k<int(item.size());k++)for(M z=item[k].u;z;z&=z-1)by[countr_zero(z)].push_back(k);
 vector<vector<int>> mandatory;
 auto pu=metrics(plane);
 for(M m=plane;m;m&=m-1){
    int i=countr_zero(m),n=degree(i,plane);
    if(by[i].empty()){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}
    mandatory.push_back(by[i]);
    if(n>3)continue;
    for(M g=(n==2?pu.q:pu.p);g;g&=g-1){
        M s=flag(countr_zero(g));vector<int> opts;
        for(int k:by[i])if(!((n==2?item[k].q:item[k].p)&s))opts.push_back(k);
        if(opts.empty()){cout<<"NONE "<<plane<<" "<<w<<" 0 0 0"<<endl;return 0;}mandatory.push_back(move(opts));
    }
 }
'''+src[j:]
i=src.index(' array<int,5> per=');j=src.index(' vector<vector<int>> starts;',i)
src=src[:i]+''' for(auto &g:sym){
   if(image(plane,g)!=plane)continue;
   for(int k=0;k<lim;k++)if(auto p=ids.find(image(item[k].u,g));p!=ids.end())least[k]=min(least[k],p->second);
 }
'''+src[j:]
src=src.replace('plane=stoul(argv[1]);','init();plane=stoul(argv[1]);').replace('if(argc>4&&idx%atoi(argv[4])!=atoi(argv[3]))continue;', 'if(argc>5&&idx%atoi(argv[5])!=atoi(argv[4]))continue;')
Path('ordgrid.cpp').write_text(src)
