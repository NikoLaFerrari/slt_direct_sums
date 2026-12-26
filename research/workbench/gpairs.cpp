#define main dontmain
#include <unordered_set>
#include "top5.cpp"
#undef main
using S=array<M,3>;
struct State {
    S u;
    M priv,b2,b3,b4,global;
    State(S x):u(x){
        global=x[0]|x[1]|x[2];
        priv=global&~((x[0]&x[1])|(x[0]&x[2])|(x[1]&x[2]));
        b2=b3=b4=0;
        for(auto a:u){
            b2|=a^A.degree(a,3);
            // Number of bits with neighbors inside the mask:
            for(M t=a;t;t&=t-1){
               int i=countr_zero(t),n=popcount(A.nb[i]&a);
               if(n<=3)b3|=one(i);
               if(n<=4)b4|=one(i);
            }
        }
    }
};
static inline M df(M x,int i){
    static constexpr M masks[5]={0x55555555u,0x33333333u,0x0f0f0f0fu,0x00ff00ffu,0x0000ffffu};
    return ((x&masks[i])<<(1<<i))|((x&~masks[i])>>(1<<i));
}
// Valid with 0--2 possible extra moves by tags.
inline M deg(M u,M x,M y){
    M a=0,b=0,c=0,d=0;
    for(int i=0;i<5;i++){
        M m=df(u,i);d|=c&m;c|=b&m;b|=a&m;a|=m;
    }
    return u&(d|(c&(x|y))|(b&x&y));
}
using mat=array<S,3>;
int test(const State &a,const State &b){
    if((a.priv&b.b2)|(b.priv&a.b2))return 0;
    if(a.priv&b.priv&(a.b3|b.b3))return 1;
    mat k;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)k[i][j]=a.u[i]&b.u[j];
    for(;;){
        bool change=false;
        for(int i=0;i<3;i++){
            for(int j=0;j<3;j++){
                M u=k[i][j];
                M x=k[i][(j+1)%3]|k[i][(j+2)%3];
                M y=k[(i+1)%3][j]|k[(i+2)%3][j];
                M v=deg(u,x,y);
                if(u!=v){
                    if((u^v)&~(x&y))return 2;
                    k[i][j]=v;change=true;
                }
            }
        }
        if(!change)break;
    }
    // A word in only one cell of a row or column forces that cell,
    // a cycle of forced cells shattering the same pair is impossible.
    mat r;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        M x=k[i][(j+1)%3]|k[i][(j+2)%3];
        M y=k[(i+1)%3][j]|k[(i+2)%3][j];
        r[i][j]=k[i][j]&~(x&y);
    }
    mat e;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)e[i][j]=A.shatters(r[i][j],2);
    for(int i=0;i<3;i++){
        M x=e[i][0]&e[(i+1)%3][0],y=e[i][1]&e[(i+1)%3][1],z=e[i][2]&e[(i+1)%3][2];
        if((x&y)|(x&z)|(y&z))return 3;
    }
    return 4;
}
int main(int argc,char **argv){
 M u,x,y,z;map<M,vector<State>> v;
 while(cin>>u>>x>>y>>z)v[u].emplace_back(S{x,y,z});
 for(auto &[key,ws]:v){
    int n=ws.size();
    if(argc>1&&n>atoi(argv[1]))continue;
    int total=0;long long t=0;
    array<long long,5> cnt{};
    vector<vector<int>> adj(n);
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        int r=test(ws[i],ws[j]);
        cnt[r]++;
        if(r==4){adj[i].push_back(j);total++;}
    }
    for(int i=0;i<n;i++)for(int j:adj[i]){
        auto pos=adj[i].begin();
        for(int k:adj[j]){
            while(pos<adj[i].end() && *pos<k)++pos;
            if(pos!=adj[i].end() && *pos==k)t++;
        }
    }
    cout<<key<<" "<<n;for(auto val:cnt)cout<<" "<<val;cout<<" "<<t<<endl;
 }
}
