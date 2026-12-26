// Constructing examples at the first higher-rank threshold.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <fstream>
#include <cmath>
#include <random>
#include <vector>
#include <string>
#include <cstring>
using namespace std;
constexpr int MAXN=20, MAXP=MAXN*MAXN;
using row=array<int,3>;
struct graph {
    bool edge[MAXN][MAXN]{};
    bool deg(int n,int d) const {
        int a[MAXN]{},b[MAXN]{},t=0;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(edge[i][j])a[i]++,b[j]++,t++;
        bool changed;
        do {
            changed=false;
            for(int i=0;i<n;++i)if(a[i]&&a[i]<=d){
                for(int j=0;j<n;++j) if(b[j]&&edge[i][j])b[j]--,t--;
                a[i]=0;changed=true;
            }
            for(int j=0;j<n;++j)if(b[j]&&b[j]<=d){
                for(int i=0;i<n;++i) if(a[i]&&edge[i][j])a[i]--,t--;
                b[j]=0;changed=true;
            }
        }while(changed);
        return !t;
    }
};
mt19937 rng;
int draw(int n){return rng()%n;}
struct factor {
    int n,d;
    array<graph,3> G;
    vector<row> T;
    void recalc(){
        T.clear();
        for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(G[0].edge[a][b])
            for(int c=0;c<n;c++) if(G[1].edge[b][c]&&G[2].edge[c][a]) T.push_back({a,b,c});
    }
    void start(int sz,int k,int mode){
        n=sz;d=k;G={};
        for(int i=0;i<3;i++) {
            if(mode==0){
                vector<int>a(n),b(n);iota(a.begin(),a.end(),0);iota(b.begin(),b.end(),0);
                shuffle(a.begin(),a.end(),rng);shuffle(b.begin(),b.end(),rng);
                for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x<d||y<d) G[i].edge[a[x]][b[y]]=1;
            }else if(mode==1){
                for(int x=0;x<n;x++)for(int y=0;y<n;y++) if(x>=4||y>=4||x==y&&x!=3||x==3&&y!=(i+1)%3&&y<3||y==3&&x!=i&&x<3)
                    G[i].edge[x][y]=1;
            }else{
                vector<int> a(n),b(n);iota(a.begin(),a.end(),0);iota(b.begin(),b.end(),0);
                shuffle(a.begin(),a.end(),rng);shuffle(b.begin(),b.end(),rng);
                for(int x=0;x<d;x++)for(int y=0;y<d;y++)G[i].edge[a[x]][b[y]]=1;
                int x=d,y=d;
                while(x<n||y<n) {
                    if(y==n||(x<n&&draw(2))){shuffle(b.begin(),b.begin()+y,rng);
                        for(int z=0;z<d;z++)G[i].edge[a[x]][b[z]]=1;x++;}
                    else{shuffle(a.begin(),a.begin()+x,rng);
                        for(int z=0;z<d;z++)G[i].edge[a[z]][b[y]]=1;y++;}
                }
            }
            assert(G[i].deg(n,d));
        }
        recalc();
    }
    void mutate(){
        int i=draw(3);graph& g=G[i];
        if(draw(6)==0){
           int x=draw(n),y=(x+1+draw(n-1))%n;
           if(draw(2))for(int j=0;j<n;j++)swap(g.edge[x][j],g.edge[y][j]);
           else for(int j=0;j<n;j++)swap(g.edge[j][x],g.edge[j][y]);
        } else {
            for(int t=0;t<40;t++){
                int x,y,z,w;
                do{x=draw(n);y=draw(n);}while(!g.edge[x][y]);
                do{z=draw(n);w=draw(n);}while(g.edge[z][w]);
                g.edge[x][y]=0;g.edge[z][w]=1;
                if(g.deg(n,d))break;
                g.edge[x][y]=1;g.edge[z][w]=0;
            }
        }
        recalc();
    }
    void save(ostream& os)const {
        os<<n<<" "<<d<<" "<<T.size()<<"\n";
        for(auto& a:T)os<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";
    }
};
static int countline[3][MAXP*MAXP];
static int id[3][MAXN][MAXN];
int sizes[3];
void line_ids(const factor& f, int out[3][MAXN][MAXN],int s[3]){
    for(int i=0;i<3;i++){
        s[i]=0;
        for(int x=0;x<f.n;x++)for(int y=0;y<f.n;y++)if(f.G[i].edge[x][y])out[i][x][y]=s[i]++;
    }
}
int left_k=0,steps=0;
double assess(const factor& F,const factor& G,int goal){
    // simultaneous rounds
    steps=left_k=0;
    int a[3][MAXN][MAXN],b[3][MAXN][MAXN],p[3],q[3];
    line_ids(F,a,p);line_ids(G,b,q);
    for(int i=0;i<3;i++)memset(countline[i],0,p[i]*q[i]*sizeof(int));
    struct point {row e;int code;};
    static vector<point> v;v.clear();
    static int words[3][MAXP*MAXP];
    for(auto& x:F.T) for(auto& y:G.T) {
        row u;
        for(int i=0;i<3;i++){
            int h=(i+1)%3;
            u[i]=a[i][x[i]][x[h]]*q[i]+b[i][y[i]][y[h]];
        }
        int code=0;
        for(int i=0;i<3;i++)code|=(x[(i+2)%3]+16*y[(i+2)%3])<<(8*i);
        v.push_back({u,code});
    }
    double weight=0;
    while(!v.empty()){
        ++steps;
        for(int i=0;i<3;i++)memset(countline[i],0,p[i]*q[i]*sizeof(int));
        for(auto& u:v)for(int i=0;i<3;i++){
            auto &w=countline[i][u.e[i]];
            int x=u.code>>(8*i)&255;
            if(!w)words[i][u.e[i]]=x;
            int y=x^words[i][u.e[i]];
            w=(w+1)|(y&15?1<<20:0)|(y>>4?1<<21:0);
        }
        int n=0;
        for(auto& u:v)if(countline[0][u.e[0]]>=goal+(3<<20)&&countline[1][u.e[1]]>=goal+(3<<20)&&countline[2][u.e[2]]>=goal+(3<<20)) v[n++]=u;
        if(n==v.size()){left_k=n;return 1e5+n;}
        v.resize(n);
        weight+=double(n)/(steps+1);
    }
    return steps+log1p(weight)/4;
}
int main(int argc,char** argv){
    if(argc!=9)return 2;
    int k=atoi(argv[1]),l=atoi(argv[2]),n=atoi(argv[3]),m=atoi(argv[4]),rep=atoi(argv[5]);
    rng.seed(atoi(argv[6]));int goal=atoi(argv[7]);string name=argv[8];
    double best=0;
    for(int r=0;r<rep;r++){
        factor F,G;
        bool equal=n==m&&k==l&&r%2;
        F.start(n,k,r%4==0&&n==k+3?1:draw(2)*2);
        G.start(m,l,r%4==0&&m==l+3?1:draw(2)*2);
        if(equal)G=F;
        double now=0;
        for(int a=0;a<800;a++){
            auto X=F,Y=G;
            if(a>0){
                if(equal)X.mutate(),Y=X;
                else if(draw(2))X.mutate();
                else Y.mutate();
            }
            double score=assess(X,Y,goal);
            if(score>best){
                best=score;
                cerr<<r<<" "<<a<<" score "<<score<<" rounds "<<steps<<" left "<<left_k<<" tables "<<X.T.size()<<" "<<Y.T.size()<<endl;
                ofstream out(name);
                X.save(out);Y.save(out);
                if(left_k)return 0;
            }
            if(score>=now||uniform_real_distribution<double>(0,1)(rng)<exp((score-now)/(0.02+0.9*exp(-a/174.))))F=X,G=Y,now=score;
        }
    }
}
