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
inline bool peel2(mat &k){
    for(;;){
        bool change=false;
        for(int i=0;i<3;i++){
            for(int j=0;j<3;j++){
                M u=k[i][j];
                M x=k[i][(j+1)%3]|k[i][(j+2)%3];
                M y=k[(i+1)%3][j]|k[(i+2)%3][j];
                M v=deg(u,x,y);
                if(u!=v){
                    if((u^v)&~(x&y))return false;
                    k[i][j]=v;change=true;
                }
            }
        }
        if(!change)return true;
    }
}
inline bool force2(const mat&k,int i,int j,const vector<M>&cells){
    M x=k[i][(j+1)%3]|k[i][(j+2)%3];
    M y=k[(i+1)%3][j]|k[(i+2)%3][j];
    M v=k[i][j];
    for(auto c:cells){
        if(!(c&v))return false;
        if(c&v&~(x&y))continue;
        mat h=k;h[i][j]&=~c;
        if(peel2(h))return false;
    }
    return true;
}
inline bool bad2(const mat&k){
    for(auto &cells:A.masks[2]){
        int pars[6]={0,1,2,3,4,5};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(force2(k,i,j,cells)){
            int a=pars[i],b=pars[j+3];
            if(a==b)return true;
            for(int &v:pars)if(v==a)v=b;
        }
    }
    return false;
}
int test(const State &a,const State &b){
    if((a.priv&b.b2)|(b.priv&a.b2))return 0;
    if(a.priv&b.priv&(a.b3|b.b3))return 1;
    mat k;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)k[i][j]=a.u[i]&b.u[j];
    if(!peel2(k))return 2;
    if(bad2(k))return 3;
    return 4;
}
inline M deg5(M u,M x,M y,M z){
    M a=0,b=0,c=0,d=0,e=0;
    for(int i=0;i<5;i++){
        M m=df(u,i);e|=d&m;d|=c&m;c|=b&m;b|=a&m;a|=m;
    }
    return u&(e|(d&(x|y|z))|(c&((x&y)|(x&z)|(y&z)))|(b&x&y&z));
}
int tri(const State&a,const State&b,const State&c, bool report=false){
    M once=a.priv|b.priv|c.priv;
    M twice=(a.priv&b.priv)|(a.priv&c.priv)|(b.priv&c.priv);
    M thrice=a.priv&b.priv&c.priv;
    if((once&(a.b2|b.b2|c.b2))|(twice&(a.b3|b.b3|c.b3))|(thrice&(a.b4|b.b4|c.b4)))return 0;
    M T[3][3][3];
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int l=0;l<3;l++)T[i][j][l]=a.u[i]&b.u[j]&c.u[l];
    while(true){
        S av{},bv{},cv{};
        bool change=false;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int l=0;l<3;l++){
            M &m=T[i][j][l];
            M x=T[(i+1)%3][j][l]|T[(i+2)%3][j][l],y=T[i][(j+1)%3][l]|T[i][(j+2)%3][l],z=T[i][j][(l+1)%3]|T[i][j][(l+2)%3];
            M f=deg5(m,x,y,z);
            if(f!=m)change=true;
            m=f;av[i]|=f;bv[j]|=f;cv[l]|=f;
        }
        if(av!=a.u || bv!=b.u ||cv!=c.u)return 1;
        if(!change)break;
    }
    if(report){for(auto x:{a,b,c})for(M v:x.u)cerr<<v<<" ";cerr<<endl;}
    return 2;
}

vector<M> xweak;
int matchTwo(const State&b,const State&c){
    int count=0;
    for(auto x:xweak){
        if(x&~b.global)continue;
        int center=0;while(center<5&&df(x,center)!=x)center++;
        assert(center<5);
        State a({x,b.global,b.global});
        if(tri(a,b,c)!=2){
            // Here the two unfixed planes are only upper bounds and
            // need not be fully covered. Check directly on their grid.
        }
        mat h;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)h[i][j]=x&b.u[i]&c.u[j];
        M full=0;
        for(;;){
           bool alt=false;full=0;
           for(int i=0;i<3;i++)for(int j=0;j<3;j++){
              M &v=h[i][j];
              M y=h[(i+1)%3][j]|h[(i+2)%3][j];
              M z=h[i][(j+1)%3]|h[i][(j+2)%3];
              M u=deg(v,y,z); if(u!=v)alt=true;v=u;full|=u;
           }
           if(!alt)break;
        }
        if(full!=x)continue;
        bool possible=true;
        for(int j=0;j<5;j++)if(j!=center){
            int n=0,key=one(j)|one(center);
            for(auto &row:h)for(M m:row){
                int p=0;for(;m;m&=m-1)p|=one(countr_zero(m)&key);
                if(popcount(unsigned(p))==4)++n;
            }
            if(n<4)possible=false;
        }
        if(!possible)continue;
        cerr<<x;for(auto&f:{b,c})for(auto v:f.u)cerr<<" "<<v;cerr<<"\n";
        ++count;
    }
    return count;
}

int main(int argc,char **argv){
 init_sym();for(M x:orbit(996159))xweak.push_back(x);
 M u,x,y,z;map<M,vector<State>> v;
 while(cin>>u>>x>>y>>z)v[u].emplace_back(S{x,y,z});
 for(auto &[key,ws]:v){
    int n=ws.size();
    if(argc>1&&n>atoi(argv[1]))continue;
    int total=0;long long t=0; array<long long,3> ends{};
    array<long long,5> cnt{};
    vector<vector<int>> adj(n);
    // P_i & F_j and P_j & F_i must be empty.
    int chunks=(n+63)/64;
    vector<array<uint64_t,64>> blocked(chunks);
    for(int i=0;i<n;i++){
        M p=ws[i].priv, f=ws[i].b2|(p&ws[i].b3);
        uint64_t val=uint64_t(p)|(uint64_t(f)<<32);
        for(;val;val&=val-1)blocked[i>>6][countr_zero(val)]|=1ull<<(i&63);
    }
    for(int i=0;i<n;i++){
        M p=ws[i].priv,f=ws[i].b2|(p&ws[i].b3);
        uint64_t val=uint64_t(f)|(uint64_t(p)<<32);
        int ids[64],count=0;
        for(;val;val&=val-1)ids[count++]=countr_zero(val);
        for(int b=0;b<=i/64;b++){
            uint64_t vs=b<i/64?~0ull:(~0ull>>(63-(i&63)));
            const auto &tab=blocked[b];
            for(int t=0;t<count && vs;t++)vs&=~tab[ids[t]];
            for(;vs;vs&=vs-1){
                int j=64*b+countr_zero(vs);
                int r=test(ws[i],ws[j]);
                cnt[r]++;
                if(r==4){total+=matchTwo(ws[i],ws[j]);}
            }
        }
    }
    for(int i=0;i<n;i++)for(int j:adj[i]){
        auto pos=adj[i].begin();
        for(int k:adj[j]){
            while(pos<adj[i].end() && *pos<k)++pos;
            if(pos!=adj[i].end() && *pos==k){t++;ends[tri(ws[i],ws[j],ws[k],true)]++;}
        }
    }
    cout<<key<<" "<<n;for(auto val:cnt)cout<<" "<<val;cout<<" "<<total;for(auto val:ends)cout<<" "<<val;cout<<endl;
 }
}
