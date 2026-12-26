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
// Remove every vertex not supported by any high-codegree pair.
int left_size,rounds;
double assess(const factor& f,int goal){
    auto v=f.T;
    rounds=0;left_size=0;
    double score=0;
    for(;;) {
        ++rounds;
        int line[3][MAXN][MAXN]{};
        int mx[3][MAXN]{};
        for(auto& x:v) for(int i=0;i<3;i++)line[i][x[i]][x[(i+1)%3]]++;
        for(int i=0;i<3;i++) for(int a=0;a<f.n;a++)for(int b=0;b<f.n;b++){
            int t=line[i][a][b];
            mx[i][a]=max(mx[i][a],t);
            mx[(i+1)%3][b]=max(mx[(i+1)%3][b],t);
        }
        int keep=0,c=0,s=0;
        for(int i=0;i<3;i++)for(int j=0;j<f.n;j++){c+=mx[i][j]>=goal;s+=min(mx[i][j],goal);}
        for(auto x:v)if(mx[0][x[0]]>=goal&&mx[1][x[1]]>=goal&&mx[2][x[2]]>=goal)v[keep++]=x;
        if(!keep)return score+.015*s;
        if(keep==int(v.size())){left_size=keep;return 100000+keep;}
        v.resize(keep);
        score+=1+c*.12+s*.02;
    }
}
int main(int argc,char**argv){
    if(argc!=7)return 2;
    int k=atoi(argv[1]),n=atoi(argv[2]),rep=atoi(argv[3]),goal=atoi(argv[4]);
    rng.seed(atoi(argv[5]));
    string name=argv[6];
    double best=0;
    for(int r=0;r<rep;r++){
        factor F; F.start(n,k,draw(2)*2);
        double now=0;
        for(int a=0;a<4000;a++){
            auto X=F;
            if(a)X.mutate();
            double score=assess(X,goal);
            if(score>best){
                best=score;
                cerr<<r<<" "<<a<<" score "<<score<<" rounds "<<rounds<<" left "<<left_size<<" table "<<X.T.size()<<endl;
                ofstream out(name);
                X.save(out);
                if(left_size)return 0;
            }
            if(score>=now||uniform_real_distribution<double>(0,1)(rng)<exp((score-now)/(0.02+0.8*exp(-a/1000.))))F=X,now=score;
        }
    }
}
