#define main oldmain
#include "ordlim.cpp"
#undef main
// rows attainable in a nonempty line inside a grid. If the moving
// axis is private it is denoted force. Must overcome triple uniqueness.
bool line(M s,bool force){
 auto l=metrics(s);
 M need=force?s:l.d;
 if(!need)return true;
 for(M m=l.p;m;m&=m-1){
      int idx=countr_zero(m),z=idx-1;
      int g=7;
      vector<int> levels={0,1,2};
      if(z>=0){
        levels.erase(levels.begin()+(2-z/3));
        g=((int[]){3,5,6})[z%3];
      }
      M missing=need;
      for(int pat=0;pat<8;pat++)if(!(pat&~g)){
        M v=0;for(int i=0;i<8;i++)if((i&g)==pat)v|=flag(i);
        if(z<0)missing&=~peel(s&~(v*0x010101u));
        else for(int i:levels)missing&=~peel(s&~(v<<(i*8)));
      }
      if(missing)return false;
 }
 return true;
}
int main(){init();M u;while(cin>>u){item.clear();listsub(u,0);int p=0,q=0;map<pair<int,int>,int> counts;for(auto l:item){bool a=line(l.u,true),b=line(l.u,false);p+=a;q+=b;if(a)counts[{l.tb,l.tm}]++;}cout<<u<<" "<<item.size()<<" "<<q<<" "<<p;for(auto [k,t]:counts)cout<<" "<<k.first<<"/"<<k.second<<"="<<t;cout<<endl;}}
