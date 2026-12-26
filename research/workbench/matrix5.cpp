#define main firstmain
#include <unordered_map>
#include "top5.cpp"
#undef main
int main(int argc,char **argv){
 M u=atoi(argv[1]);
 vector<array<M,4>> L;
 M tmask=A.shatters(u,3);
 for(M v=u;;v=(v-1)&u){
    if(A.degree(v,2)==v){
        M b=v^A.degree(v,3),t=A.shatters(v,3);
        if(!t||!(A.forced(v,3)&b))L.push_back({v,b,t,A.shatters(v,2)});
    }
    if(!v)break;
 }
 cerr<<"legal "<<L.size()<<endl;
 long long a=0,b=0,c=0;map<pair<int,int>,int> counts;
 for(auto [x,dx,tx,jx]:L)for(auto [y,dy,ty,jy]:L){
    if(y>x||tx&ty)continue;
    M need=(u&~(x|y))|(dx&~y)|(dy&~x);
    for(auto [z,dz,tz,jz]:L){
        if(z>y||tz&(tx|ty)||need&~z||dz&~(x|y))continue;
        a++;
        M in[3]={x,y,z};
        bool valid=true;
        for(int i=0;i<3;i++){
            M p=in[i]&~(in[(i+1)%3]|in[(i+2)%3]);
            if(!p)continue;
            // Each private word needs degree >=3 in every layer at its label.
            // If it has just three, it requires the other tag move.
            M at=in[i];
            M shared=at&~p;
            for(auto &test:A.masks[3]){
                M left=0;
                for(M q=at;q;q&=q-1){int w=countr_zero(q);if(popcount(A.nb[w]&at)+int(shared>>w&1)<=3)left|=one(w);}
                for(M f:test){
                    M g=at&~f;
                    for(;;){
                        M h=A.degree(g,2)&(shared|A.degree(g,3));if(g==h)break;g=h;
                    }
                    left&=~g;
                    if(!left)break;
                }
                if(left){valid=false;break;}
            }
            if(!valid)break;
        }
        if(!valid)continue;
        b++;
        int fee=popcount(jx)+popcount(jy)+popcount(jz);
        counts[{fee,popcount(tx|ty|tz)}]++;
        if(argc>2)cout<<x<<" "<<y<<" "<<z<<" "<<fee<<"\n";
    }
 }
 cerr<<"triples "<<a<<" after "<<b<<endl;
 for(auto [p,v]:counts)cerr<<p.first<<" "<<p.second<<" "<<v<<endl;
}
