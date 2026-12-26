#define main firstmain
#include "top5.cpp"
#undef main
int main(int argc,char **argv){
 init_sym();
 vector<M> ms=maximal();vector<set<M>> sets;
 for(M c:ms)sets.push_back(orbit(c));
 string ln;
 while(getline(cin,ln)){
    unsigned u=0;
    sscanf(ln.c_str(),"%*s %u",&u);
    int s=0;set<M> poss;
    for(int j=0;j<ms.size();j++){
        for(M g:sets[j])if(!(u&~g)){poss.insert(g);s++;}
    }
    cout<<u<<" "<<s;
    for(M c:poss)cout<<" "<<c;cout<<endl;
 }
}
