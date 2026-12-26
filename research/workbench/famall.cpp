#define main firstmain
#include <unordered_map>
#include "top5.cpp"
#undef main
M clash(M u,M v){
    M private_v=u&~v;
    M common=u&v;
    M deg2=u^A.degree(u,3);
    if(deg2&private_v)return 1;
    M d2=deg2,d3=0;
    for(M h=u;h;h&=h-1){
        int w=countr_zero(h),d=popcount(A.nb[w]&u)-int(private_v>>w&1);
        if(d<=2)d2|=one(w);
        if(d<=3)d3|=one(w);
    }
    for(int k=2;k<=3;k++){
        M need=k==2?d2:d3;
        for(auto &q:A.masks[k]){
            M out=0;
            for(M f:q){
                M m=u&~f;
                for(;;){
                    M n=A.degree(m,2)&(common|A.degree(m,3));
                    if(n==m)break;
                    m=n;
                }
                out|=m;
                if((out&need)==need)break;
            }
            if(need&~out)return 1;
        }
    }
    return 0;
}
using key=array<M,3>;
struct cached {
 unordered_map<uint64_t,int> vals;
 int get(M u,M v){
    uint64_t k=(uint64_t(u)<<32)|(u&v);
    if(!vals.count(k))vals[k]=clash(u,v);
    return vals[k];
 }
} memo;
int main(int argc,char **argv){
 init_sym();
 vector<pair<M,M>> small;
 for(int i=1;i<argc;i++){
    M f=strtoul(argv[i],nullptr,10);
    for(M u:orbit(f))small.emplace_back(u,A.shatters(u,3));
 }
 cerr<<"small "<<small.size()<<endl;
 vector<pair<M,M>> big;
 M t,u,n,h,j;
 ifstream in("orbit5.txt");
 while(in>>t>>u>>n>>h>>j){
    if(t==4)for(M w:orbit(u))big.emplace_back(w,A.shatters(w,3));
 }
 big.insert(big.end(),small.begin(),small.end());
 vector<M> by[1024];
 for(auto [u,q]:big)for(M z=(~q)&1023;z;z=(z-1)&((~q)&1023))if(popcount(z)==6)by[z].push_back(u);
 for(int i=1;i<argc;i++){
    M x=strtoul(argv[i],nullptr,10); if(x!=16383 && x!=1013631)continue;
    M sx=A.shatters(x,3);
    long long pass[8]={};
    for(auto [y,sy]:small){
        if(sx&sy)continue;
        if(A.shatters(x|y,4))continue;
        pass[0]++;
        for(M z:by[sx|sy]){
            M u=x|y|z;
            pass[1]++;
            if((x^A.degree(x,3))&~(y|z))continue;
            if((y^A.degree(y,3))&~(x|z))continue;
            if((z^A.degree(z,3))&~(x|y))continue;
            pass[2]++;
            if(A.shatters(u,4))continue;
            pass[3]++;
            if(A.degree(u,3)!=u)continue;
            pass[4]++;
            if(memo.get(x,y|z)||memo.get(y,x|z))continue;
            pass[5]++;
            if(memo.get(z,x|y))continue;
            pass[6]++;
            cout<<x<<" "<<y<<" "<<z<<"\n";
        }
    }
    cerr<<x;for(auto val:pass)cerr<<" "<<val;cerr<<endl;
 }
}
