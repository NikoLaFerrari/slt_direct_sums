#define main firstmain
#include "top5.cpp"
#undef main
int main(int argc,char **argv){
 init_sym();
 int mx=10;
 if(argc>1)mx=atoi(argv[1]);
 ifstream layers("low5.bin",ios::binary);
 vector<M> by[1024];
 M x;
 while(layers.read((char*)&x,4)){
    M j=A.shatters(x,2);
    if(popcount(j)<=mx)by[j].push_back(x);
 }
 for(int i=1;i<=1023;i++)if(by[i].size() && i<32)cerr<<i<<" "<<by[i].size()<<endl;
}
