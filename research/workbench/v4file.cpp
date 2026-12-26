#include <unordered_set>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <fstream>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
#include <iostream>
using namespace std;
using msk=unsigned;
using cnt=long long;
constexpr int U=1<<15;
inline int pc(msk a){return popcount(a);}
struct layer{
    msk mask, x,y;
    int r,a,b;
    bool operator<(layer const& other)const{return make_pair(r,mask)<make_pair(other.r,other.mask);}
};
using word=uint64_t;
struct PairFilter{
    unordered_set<word> opt[8][8];
    word label(int n,msk* a){
        for(int i=1;i<n;i++){
            int p=i;msk x=a[i];
            while(p&&x<a[p-1])a[p]=a[p-1],--p;
            a[p]=x;
        }
        word r=0;
        for(int i=0;i<n;i++)r=r*128+a[i];
        return r;
    }
    void add(int n,int m,msk* a){
        int p[7]={0,1,2,3,4,5,6};
        do{
            msk b[7]={};
            for(int i=0;i<n;i++)for(msk h=a[i];h;h&=h-1)b[i]|=1u<<p[countr_zero(h)];
            opt[n][m].insert(label(n,b));
        }while(next_permutation(p,p+m));
    }
    void init(){
        ifstream file("pairs4.txt");
        int n,m,l;
        while(file>>n>>m>>l){
            msk a[7],b[7]={};
            for(int i=0;i<n;i++){
                file>>a[i];
                for(msk h=a[i];h;h&=h-1)b[countr_zero(h)]|=1u<<i;
            }
            add(n,m,a);add(m,n,b);
        }
    }
} filt;
cnt nov[6][32][32];
struct Blocks{
    msk row[3][50],mrg[32],longs[32];
    int X[32],Y[32],Z[32],h,n,c;
    msk comp[32];
    void init(int m,int b,int k){
        h=n=c=0;
        fill(row[0],row[0]+m*b,0);fill(row[1],row[1]+m*k,0);fill(row[2],row[2]+b*k,0);
    }
    void put(int m,int b,int x,int y,int z){
        msk a=1u<<n;
        row[0][x*b+y]|=a;row[1][x+m*z]|=a;row[2][y+b*z]|=a;
        mrg[n]=0;
        X[n]=x;Y[n]=y;Z[n++]=z;
    }
    void lines(int f,int cnt){
        for(int i=0;i<cnt;i++){
            msk g=row[f][i];
            if(pc(g)==2){mrg[countr_zero(g)]|=g;mrg[31-countl_zero(g)]|=g;}
            else if(g)longs[h++]=g;
        }
    }
    bool check(int m,int b,int k){
        lines(0,m*b);lines(1,m*k);lines(2,b*k);
        msk rest=(1u<<n)-1;
        while(rest){
            msk todo=rest&-rest,s=0;
            while(todo){
                msk old=todo;todo=0;
                s|=old;
                for(;old;old&=old-1)todo|=mrg[countr_zero(old)];
                todo&=~s;
            }
            rest&=~s;
            bool need=false;
            for(int i=0;i<h;i++)if(pc(longs[i]&s)==1){need=true;break;}
            if(!need)return false;
            comp[c++]=s;
        }
        return true;
    }
}bl;
cnt passed[7];
struct FastTest {
    int w[3];
    int *v[3]={bl.X,bl.Y,bl.Z};
    msk slices[3][7];
    int match[3][7];
    msk imp[32];
    int skip;

    bool equate(int t,msk g){
        if(w[t]!=4||pc(g)<2)return true;
        if(pc(g)>2)return false;
        int a=countr_zero(g),b=31-countl_zero(g);
        if((match[t][a]&&match[t][a]!=b+1)||(match[t][b]&&match[t][b]!=a+1))return false;
        match[t][a]=b+1;match[t][b]=a+1;
        return true;
    }
    bool requirements(int a,int b,msk g){
        for(int i=0;i<w[a];i++){
            msk e=slices[a][i]&g;
            if(pc(e)<2)continue;
            int first=countr_zero(e);
            msk u=1u<<v[b][first];
            for(e&=e-1;e;e&=e-1)u|=1u<<v[b][countr_zero(e)];
            if(pc(u)<2)continue;
            for(int j=0;j<i;j++){
                msk f=slices[a][j]&g;
                if(pc(f)<2)continue;
                msk x=0;
                for(;f;f&=f-1)x|=1u<<v[b][countr_zero(f)];
                if(pc(u&x)>=2&&(!equate(a,1u<<i|1u<<j)||!equate(b,u&x)))return false;
            }
        }
        return true;
    }
    bool basic(int m,int b,int k){
        w[0]=m;w[1]=b;w[2]=k;
        for(auto &a:slices)fill(a,a+7,0);
        for(auto &a:match)fill(a,a+7,0);
        for(int i=0;i<bl.n;i++)for(int t=0;t<3;t++)slices[t][v[t][i]]|=1u<<i;
        for(int t=0;t<3;t++)if(w[t]==4){
            msk line[4]={};
            for(int i=0;i<w[t];i++){
                for(msk z=slices[t][i];z;z&=z-1){
                    int j=countr_zero(z);
                    auto g=t==0?bl.row[2][bl.Y[j]+b*bl.Z[j]]:t==1?bl.row[1][bl.X[j]+m*bl.Z[j]]:bl.row[0][bl.X[j]*b+bl.Y[j]];
                    line[i]|=g;
                }
                for(int l=0;l<i;l++)if(!(line[i]&slices[t][l]))return false;
            }
            for(int s=0;s<3;s++)if(s!=t){
                for(int i=0;i<w[s];i++){
                    msk g=slices[s][i],p=0;
                    for(;g;g&=g-1)p|=1u<<v[t][countr_zero(g)];
                    if(pc(p)==2&&!equate(t,p))return false;
                }
            }
        }
        return true;
    }
    bool rect(){
        for(int t=0;t<bl.c;t++){
            msk g=bl.comp[t];
            if(pc(g)<4)continue; // n>=20, so 4 cells already cost enough
            if(!requirements(0,1,g)||!requirements(0,2,g)||!requirements(1,2,g))return false;
        }
        return true;
    }
    bool closure(){
        msk all=(1u<<bl.n)-1;
        for(int j=0;j<bl.c;j++)imp[j]=0;
        for(int j=0;j<bl.c;j++){
            // which cells disappear if block j is absent?
            msk remain=all^bl.comp[j],old;
            do{
                old=remain;
                for(int i=0;i<bl.h;i++){
                    msk g=remain&bl.longs[i];
                    if(pc(g)==1){
                        for(int t=0;t<bl.c;t++)if(bl.comp[t]&g){remain^=bl.comp[t];break;}
                    }
                }
            }while(old!=remain);
            for(int t=0;t<bl.c;t++)if(!(remain&bl.comp[t]))imp[t]|=bl.comp[j];
        }
        for(int t=0;t<bl.c;t++){
            msk g=imp[t];
            if(pc(g)>=4&&g!=bl.comp[t]&&(!requirements(0,1,g)||!requirements(0,2,g)||!requirements(1,2,g)))return false;
            if(pc(g)<8)continue;
            bool need=false;
            for(int i=0;i<bl.h;i++)if(pc(bl.longs[i]&g)==1){need=true;break;}
            if(!need)return false;
        }
        return true;
    }
}test;


ofstream ds("v4pass.dat",ios::binary);
void putdata(int m,int b,int k){
    unsigned short buf[64];int t=0;
    buf[t++]=m;buf[t++]=b;buf[t++]=k;buf[t++]=bl.n;
    for(int i=0;i<bl.n;i++)buf[t++]=(bl.Z[i]*b+bl.Y[i])*m+bl.X[i];
    ds.write((char*)buf,t*2);
}
struct Pair{
    int m,n,l;
    vector<int> va,vb;
    vector<layer> layers;
    vector<int> lists[U];
    vector<msk> incx,incy;
    template<class T> void clear(T& z,int n){z.clear();z.resize(n);}
    int rnot[U];
    bool read(istream& file){
        if(!(file>>m>>n>>l))return false;
        layers.clear();va.clear();vb.clear();
        clear(incx,m);clear(incy,n);
        for(int i=0;i<m;i++){
            int t;file>>t;
            for(int j=0;j<n;j++)if(t>>j&1){
                incx[i]|=1u<<va.size();incy[j]|=1u<<va.size();
                va.push_back(i);vb.push_back(j);
            }
        }
        assert((int)va.size()==l);
        return true;
    }
    void prepare(int k){
        layers.clear();
        int cap=min(l,31-4*(k-1));
        for(int i=0;i<1<<l;i++)lists[i].clear(),rnot[i]=0;
        for(msk mask=1;mask<(1u<<l);mask++){
            if(pc(mask)<4||pc(mask)>cap)continue;
            int cc=pc(mask);
            msk x=0,y=0;
            bool ok=true;
            for(int i=0;i<m;i++){
                msk g=mask&incx[i];if(pc(g)==1){ok=false;break;}if(g)x|=1u<<i;
            }
            if(!ok||cc-2*pc(x)>31-2*l)continue;
            for(int j=0;j<n;j++){
                msk g=mask&incy[j];if(pc(g)==1){ok=false;break;}if(g)y|=1u<<j;
            }
            if(!ok||cc-2*pc(y)>31-2*l)continue;
            layers.push_back({mask,x,y,cc,cc-2*pc(x),cc-2*pc(y)});
        }
        sort(layers.begin(),layers.end());
        for(int i=0;i<(int)layers.size();i++){
            auto z=layers[i].mask;
            for(msk h=z;;h=(h-1)&z){
                lists[h].push_back(i);
                if(!h)break;
            }
            rnot[z]=i+1;
        }
    }
    int order[8],k;
    cnt hits=0,visited=0;
    cnt total[32]={};
    void found(int s){
        ++hits;total[s]++;
        msk u[7],v[7];
        for(int i=0;i<k;i++){auto r=layers[order[i]];u[i]=r.x;v[i]=r.y;}
        if(!filt.opt[k][m].contains(filt.label(k,u)))return;
        if(!filt.opt[k][n].contains(filt.label(k,v)))return;
        passed[0]++;
        bl.init(m,n,k);
        for(int i=0;i<k;i++){
            for(msk g=layers[order[i]].mask;g;g&=g-1){
                int j=countr_zero(g);
                bl.put(m,n,va[j],vb[j],i);
            }
        }
        if(!bl.check(m,n,k))return;
        passed[1]++;
        if(!test.basic(m,n,k))return;
        passed[2]++;
        if(!test.rect())return;
        passed[3]++;
        if(!test.closure())return;
        passed[4]++;putdata(m,n,k);
        nov[0][s][bl.c]++;
    }
    void pick(int left,int start,msk absent,msk once,int cost,int excess,int f1,int f2){
        ++visited;
        if(left==1){
            if(absent||pc(once)>31-cost)return;
            int mini=max(l*2+f1-cost,l*2+f2-cost);
            const auto &h=lists[once];
            for(auto it=lower_bound(h.begin(),h.end(),start);it!=h.end();++it){
                int j=*it; auto v=layers[j];
                if(v.r+cost>31)break;
                if(v.r-v.a+cost-f1<2*l||v.r-v.b+cost-f2<2*l)continue;
                order[k-1]=j;
                found(cost+v.r);
            }
            return;
        }
        msk req=left==2?absent:0;
        int cap=min((31-cost)/left,pc(absent|once)+31-excess-2*l);
        auto &h=lists[req];
        for(auto it=lower_bound(h.begin(),h.end(),start);it!=h.end();++it){
            int j=*it;auto v=layers[j];
            if(v.r>cap)break;
            int e=excess+pc(v.mask&~(absent|once));
            int a=f1+v.a,b=f2+v.b;
            if(2*l+max({a,b,e})>=32)continue;
            msk missing=absent&~v.mask;
            if(left==2&&missing)continue;
            msk one=(once&~v.mask)|(absent&v.mask);
            order[k-left]=j;
            pick(left-1,j,missing,one,cost+v.r,e,a,b);
        }
    }
    cnt go(int q){
        k=q;hits=visited=0;
        fill(total,total+32,0);
        prepare(k);
        if(!layers.empty())pick(k,0,(1u<<l)-1,0,0,0,0,0);
        return hits;
    }
};
Pair p;
using clk=chrono::steady_clock;
int main(int argc,char**argv){
    ifstream in("pairs4.txt");
    int id=0;filt.init();
    auto t0=clk::now();
    for(;p.read(in);++id){
        if(argc>1&&p.m!=atoi(argv[1]))continue;
        if(argc>2&&p.n!=atoi(argv[2]))continue;
        for(int k=4;k<=7;k++){
            if(argc>3&&k!=atoi(argv[3]))continue;
            if(argc>4&&p.l!=atoi(argv[4]))continue;
            auto ts=clk::now();
            fill(passed,passed+7,0);cnt r=p.go(k);
            cout<<p.m<<p.n<<k<<' '<<id<<' '<<p.l<<' '<<p.layers.size()<<' '<<r<<' '<<p.visited<<' '<<chrono::duration<double>(clk::now()-ts).count();
            for(auto v:passed)cout<<' '<<v;
            cout<<endl;
        }
    }
    for(int i=1;i<=31;i++){cerr<<"size "<<i;for(int j=1;j<=31;j++)if(nov[0][i][j])cerr<<" "<<j<<":"<<nov[0][i][j];cerr<<endl;}
    cerr<<"seconds "<<chrono::duration<double>(clk::now()-t0).count()<<endl;
}
